! Instrumented dependencies for the DTRTRS control-flow trial. DTRSM writes a
! deterministic marker into the active RHS. It is a call spy, not a BLAS solver.
module observations
  implicit none
  integer :: solves, errors, badarg, expected_n, expected_rhs, expected_lda, expected_ldb
  character :: expected_uplo, expected_trans, expected_diag
  character(len=32) :: error_name
end module

logical function lsame(a, b)
  implicit none
  character, intent(in) :: a, b
  integer :: i, j
  i = iachar(a)
  j = iachar(b)
  if (i >= iachar('a') .and. i <= iachar('z')) i = i - 32
  if (j >= iachar('a') .and. j <= iachar('z')) j = j - 32
  lsame = i == j
end function

subroutine xerbla(name, argument)
  use observations
  implicit none
  character(len=*), intent(in) :: name
  integer, intent(in) :: argument
  errors = errors + 1
  badarg = argument
  error_name = name
end subroutine

subroutine dtrsm(side, uplo, trans, diag, n, nrhs, alpha, a, lda, b, ldb)
  use observations
  implicit none
  character, intent(in) :: side, uplo, trans, diag
  integer, intent(in) :: n, nrhs, lda, ldb
  double precision, intent(in) :: alpha, a(lda,*)
  double precision, intent(inout) :: b(ldb,*)
  integer :: i, j
  if (side /= 'L' .or. uplo /= expected_uplo .or. trans /= expected_trans .or. diag /= expected_diag) stop 1
  if (n /= expected_n .or. nrhs /= expected_rhs .or. lda /= expected_lda .or. ldb /= expected_ldb) stop 2
  if (alpha /= 1.0d0) stop 3
  solves = solves + 1
  do j = 1, nrhs
    do i = 1, n
      b(i,j) = b(i,j) + 50*i + j
    end do
  end do
end subroutine

program dtrtrs_driver
  use observations
  implicit none
  integer :: cases = 0
  call check('U','N','N',3,2,5,6,0, 0,1)
  call check('l','c','u',3,2,5,6,1, 0,1)
  call check('L','T','N',3,2,5,6,2, 2,0)
  call check('U','N','N',3,2,5,6,1, 1,0)
  call check('U','N','N',3,0,5,6,2, 2,0)
  call check('U','N','N',3,0,5,6,0, 0,1)
  call check('U','N','N',0,2,1,1,0, 0,0)
  call check('?','?','?',-1,-1,0,0,0,-1,0)
  call check('U','?','?',3,2,5,6,0,-2,0)
  call check('U','N','?',3,2,5,6,0,-3,0)
  call check('L','T','U',-1,2,5,6,0,-4,0)
  call check('U','N','N',3,-1,5,6,0,-5,0)
  call check('U','N','N',3,2,2,6,0,-7,0)
  call check('U','N','N',3,2,5,2,0,-9,0)
  print '(A,I0,A)', 'Passed ', cases, ' DTRTRS cases.'
contains
  subroutine check(uplo, trans, diag, n, nrhs, lda, ldb, first_zero, expect_info, expect_solves)
    character :: uplo, trans, diag
    integer :: n, nrhs, lda, ldb, first_zero, expect_info, expect_solves
    integer, parameter :: offset_a = 2, offset_b = 4
    double precision :: a(40), b(40), old_a(40), expected_b(40)
    integer :: i, j, pos, info
    cases = cases + 1
    solves = 0
    errors = 0
    badarg = 0
    error_name = ''
    expected_uplo = uplo
    expected_trans = trans
    expected_diag = diag
    expected_n = n
    expected_rhs = nrhs
    expected_lda = lda
    expected_ldb = ldb
    a = [(dble(10 + i), i=1,size(a))]
    b = [(dble(100 + i), i=1,size(b))]
    if (first_zero > 0) then
      do i = first_zero, n
        a(offset_a + (i-1)*lda + i) = 0
      end do
    end if
    old_a = a
    expected_b = b
    if (expect_solves == 1) then
      do j = 1, nrhs
        do i = 1, n
          pos = offset_b + (j-1)*ldb + i
          expected_b(pos) = expected_b(pos) + 50*i + j
        end do
      end do
    end if
    info = -999
    call dtrtrs(uplo, trans, diag, n, nrhs, a(offset_a+1), lda, b(offset_b+1), ldb, info)
    print '(5(I0,1X),A)', cases, info, solves, errors, badarg, trim(error_name)
    if (info /= expect_info .or. solves /= expect_solves) stop 4
    if (expect_info < 0) then
      if (errors /= 1 .or. badarg /= -expect_info .or. error_name /= 'DTRTRS') stop 5
    else
      if (errors /= 0) stop 6
    end if
    if (any(a /= old_a) .or. any(b /= expected_b)) stop 7
  end subroutine
end program
