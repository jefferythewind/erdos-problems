from math import isqrt
def solve(B,limit):
 sf=bytearray([1])*(B+1)
 for i in range(2,isqrt(B)+1):sf[i*i::i*i]=bytes(B//(i*i))
 for b in range(7,B+1,8):
  if not sf[b]:continue
  m,d=0,1
  a0=a=isqrt(b)
  x0,x1=0,1
  y0,y1=1,0
  while 1:
   x0,x1=x1,x1*a+x0
   if x1>limit:break
   y0,y1=y1,y1*a+y0
   m=d*a-m
   d=(b-m*m)//d
   if d==2 and y1%b==0 and x1*x1-b*y1*y1==2:
    yield b,x1,y1//b
   a=(a0+m)//d
if __name__=='__main__':
 for b,x,y in solve(10**6,10**40):
  L=(x-2)**2;H=x*x-2
  for t in range(2,10001):
   k=isqrt(L//(t**3))+1
   if k*k*t**3<H and k*k*t**3!=(x-1)**2:break
  else:t=0
  print(b,x,y,t)
