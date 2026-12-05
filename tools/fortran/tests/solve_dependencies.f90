module solve_observe
  use iso_c_binding
  implicit none
  integer(c_int), bind(C) :: solve_count, solve_events(6,8)
contains
  subroutine record(a,b,c,d,e,f)
    integer :: a,b,c,d,e,f
    solve_count = solve_count+1
    if (solve_count > 8) stop 10
    solve_events(:,solve_count)=[a,b,c,d,e,f]
  end subroutine
end module

logical function lsame(a,b)
  implicit none
  character :: a,b
  integer :: ia,ib
  ia=ichar(a)
  ib=ichar(b)
  if (ia>=97.and.ia<=122) ia=ia-32
  if (ib>=97.and.ib<=122) ib=ib-32
  lsame=ia==ib
end function

subroutine xerbla(name,id)
  use solve_observe
  implicit none
  character(*) :: name
  integer :: id
  if (name /= 'DGETRS') stop 11
  call record(1,id,0,0,0,0)
end subroutine

subroutine dtrsm(side,uplo,trans,diag,n,r,alpha,a,lda,b,ldb)
  use solve_observe
  implicit none
  character :: side,uplo,trans,diag
  integer :: n,r,lda,ldb,i,j,k,row
  double precision :: alpha,a(lda,*),b(ldb,*)
  logical :: lower,forward
  if (side /= 'L' .or. alpha /= 1D0) stop 12
  lower=uplo=='L'
  forward=lower .eqv. (trans=='N')
  call record(2,ichar(uplo),ichar(trans),ichar(diag),n,r)
  do j=1,r
    do i=1,n
      row=merge(i,n-i+1,forward)
      do k=1,n
        if ((forward.and.k>=row).or.(.not.forward.and.k<=row)) cycle
        if (trans=='N') then
          b(row,j)=b(row,j)-a(row,k)*b(k,j)
        else
          b(row,j)=b(row,j)-a(k,row)*b(k,j)
        end if
      end do
      if (diag=='N') then
        if (a(row,row)==0D0) then
          ! Diagnostic sentinel for an out-of-domain call on a singular factor.
          b(row,j)=91D0
        else
          b(row,j)=b(row,j)/a(row,row)
        end if
      end if
    end do
  end do
end subroutine
