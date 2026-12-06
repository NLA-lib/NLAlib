! Traced native BLAS kernels for the two modes used by the DGETRF2 panel.
module panel_trace
  use iso_c_binding, only: c_double, c_ptr, c_associated, c_loc
  implicit none
  type(c_ptr) :: a11, a12, a21, a22
  integer :: calls = 0
contains
  logical function at(x, expected)
    real(c_double), target, intent(in) :: x
    type(c_ptr), intent(in) :: expected
    at = c_associated(c_loc(x), expected)
  end function
end module

subroutine dtrsm(side, uplo, trans, diag, m, n, alpha, a, lda, b, ldb)
  use panel_trace
  implicit none
  character, intent(in) :: side, uplo, trans, diag
  integer, intent(in) :: m, n, lda, ldb
  real(c_double), intent(in) :: alpha, a(lda,*)
  real(c_double), intent(inout) :: b(ldb,*)
  integer :: i, j, k
  if (calls /= 0 .or. side//uplo//trans//diag /= 'LLNU') error stop 'DTRSM call order or flags'
  if (m /= 2 .or. n /= 2 .or. lda /= 7 .or. ldb /= 7 .or. alpha /= 1) error stop 'DTRSM scalar arguments'
  if (.not. at(a(1,1), a11) .or. .not. at(b(1,1), a12)) error stop 'DTRSM addresses'
  do j = 1, n
    do i = 1, m
      do k = 1, i-1
        b(i,j) = b(i,j) - a(i,k) * b(k,j)
      end do
    end do
  end do
  calls = 1
end subroutine

subroutine dgemm(transa, transb, m, n, k, alpha, a, lda, b, ldb, beta, c, ldc)
  use panel_trace
  implicit none
  character, intent(in) :: transa, transb
  integer, intent(in) :: m, n, k, lda, ldb, ldc
  real(c_double), intent(in) :: alpha, beta, a(lda,*), b(ldb,*)
  real(c_double), intent(inout) :: c(ldc,*)
  real(c_double) :: dot
  integer :: i, j, q
  if (calls /= 1 .or. transa//transb /= 'NN') error stop 'DGEMM call order or flags'
  if (m /= 3 .or. n /= 2 .or. k /= 2 .or. alpha /= -1 .or. beta /= 1) error stop 'DGEMM scalars'
  if (lda /= 7 .or. ldb /= 7 .or. ldc /= 7) error stop 'DGEMM leading dimensions'
  if (.not. at(a(1,1), a21) .or. .not. at(b(1,1), a12) .or. .not. at(c(1,1), a22)) error stop 'DGEMM addresses'
  if (any(b(1:2,1) /= [5d0/8,57d0/64]) .or. any(b(1:2,2) /= [-7d0/8,109d0/64])) error stop 'DGEMM solved U12'
  do j = 1, n
    do i = 1, m
      dot = 0
      do q = 1, k
        dot = dot + a(i,q) * b(q,j)
      end do
      c(i,j) = beta*c(i,j) + alpha*dot
    end do
  end do
  calls = 2
end subroutine

program panel_driver
  use panel_trace
  implicit none
  integer :: i
  real(c_double), target :: words(32)
  real(c_double) :: expected(size(words))
  words = [(dble(100+i), i=1,size(words))]
  words(3:7) = [4d0, 3d0/8, 1d0/2, -5d0/8, 3d0/4]
  words(10:14) = [2d0, 3d0, 3d0/8, 7d0/8, -1d0/2]
  words(17:21) = [5d0/8, 9d0/8, 2d0, 3d0/4, -5d0/4]
  words(24:28) = [-7d0/8, 11d0/8, -3d0/4, 5d0/4, 7d0/8]
  expected = words
  expected(17:21) = [5d0/8, 57d0/64, 693d0/512, 185d0/512, -163d0/128]
  expected(24:28) = [-7d0/8, 109d0/64, -487d0/512, -403d0/512, 305d0/128]
  a11 = c_loc(words(3))
  a12 = c_loc(words(17))
  a21 = c_loc(words(5))
  a22 = c_loc(words(19))
  call panel(5, 2, 2, words(3), 7)
  if (calls /= 2 .or. any(words /= expected)) error stop 'panel result or frame'
  print '(A)', 'Passed native DGETRF2 panel call order, BLAS arguments, base addresses and all 32 words.'
end program
