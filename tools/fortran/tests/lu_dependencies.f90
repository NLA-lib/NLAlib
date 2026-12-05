! Controlled dependency implementations for native DGETF2 comparisons.
module observations
  use iso_c_binding, only: c_int
  implicit none
  integer(c_int), bind(c, name="lu_event_count") :: count
  integer(c_int), bind(c, name="lu_events") :: events(6,64)
contains
  subroutine record(code, args)
    integer, intent(in) :: code, args(:)
    if (count >= size(events,2) .or. size(args) >= size(events,1)) error stop 1
    count = count + 1
    events(:,count) = 0
    events(1,count) = code
    events(2:1+size(args),count) = args
  end subroutine
end module

subroutine xerbla(name, argument)
  use observations
  implicit none
  integer :: argument
  character(len=*) :: name
  if (name /= 'DGETF2') error stop 2
  call record(1, [argument])
end subroutine

double precision function dlamch(flag)
  use observations
  implicit none
  character :: flag
  if (flag /= 'S') error stop 3
  call record(2, [iachar(flag)])
  dlamch = tiny(1.0d0)
end function

integer function idamax(n, x, inc)
  use observations
  implicit none
  integer :: n, inc, i
  double precision :: x(*)
  if (n < 1 .or. inc < 1) error stop 4
  idamax = 1
  do i = 2,n
    if (abs(x(1+(i-1)*inc)) > abs(x(1+(idamax-1)*inc))) idamax = i
  end do
  call record(3, [n,inc,idamax])
end function

subroutine dswap(n, x, incx, y, incy)
  use observations
  implicit none
  integer :: n, incx, incy, i, ix, iy
  double precision :: x(*), y(*), temp
  call record(4, [n,incx,incy])
  do i = 0,n-1
    ix = 1 + i*incx
    iy = 1 + i*incy
    temp = x(ix)
    x(ix) = y(iy)
    y(iy) = temp
  end do
end subroutine

subroutine dscal(n, alpha, x, incx)
  use observations
  implicit none
  integer :: n, incx, i
  double precision :: alpha, x(*)
  call record(5, [n,incx])
  do i = 0,n-1
    x(1+i*incx) = x(1+i*incx) * alpha
  end do
end subroutine

subroutine dger(m, n, alpha, x, incx, y, incy, a, lda)
  use observations
  implicit none
  integer :: m, n, incx, incy, lda, i, j
  double precision :: x(*), y(*), a(lda,*), alpha
  call record(6, [m,n,incx,incy,lda])
  do j = 1,n
    do i = 1,m
      a(i,j) = a(i,j) + x(1+(i-1)*incx) * (alpha * y(1+(j-1)*incy))
    end do
  end do
end subroutine
