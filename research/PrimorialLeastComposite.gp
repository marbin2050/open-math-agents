\\ Exact A038771 least-composite terms, with full ECPP certificates.
\\ Run from a directory containing PrimorialTermsWork:
\\   gp -f -q PrimorialLeastComposite.gp
\\ Optional globals PRIMORIAL_FIRST, PRIMORIAL_LAST, PRIMORIAL_REPLAY.

check(c,message)=if(!c,error(message));

semiproducts(p,cap)={
  my(L=List());
  forprime(q=p,sqrtint(cap),forprime(r=q,cap\q,listput(L,[q*r,q,r])));
  vecsort(Vec(L),1)
};

mr_failure(N,a)={
  my(d=N-1,s=valuation(d,2),z);
  d=d/2^s;z=Mod(a,N)^d;
  if(z==1||z==-1,return(0));
  for(j=1,s-1,z=z^2;if(z==-1,return(0)));
  1
};

composite_witness(N)={
  my(r=lift(Mod(2,N)^(N-1)));
  if(r!=1,return([1,2,r]));
  for(a=2,100,if(mr_failure(N,a),return([2,a,0])));
  []
};

check_witness(N,W)={
  check(N>2&&N%2==1,"odd composite test input");
  check(#W==3&&W[2]>=2&&W[2]<N,"witness format");
  if(W[1]==1,
    check(lift(Mod(W[2],N)^(N-1))==W[3]&&W[3]!=1,"Fermat witness")
  ,
    check(W[1]==2&&mr_failure(N,W[2]),"strong Miller-Rabin witness")
  );
  1
};

verify_row(row)={
  my(n=row[1],p=row[2],c=row[3],q=row[4],r=row[5],Q=row[6],C=row[7],W=row[8],L);
  check(p==prime(n+1)&&Q==prod(i=1,n,prime(i)),"primorial/index mismatch");
  check(isprime(q)&&isprime(r)&&p<=q&&q<=r&&c==q*r,"semiprime winner");
  check(c<p^3,"strict cube bound");
  check(type(C)=="t_VEC"&&C[1][1]==Q+c&&primecertisvalid(C),"full winning prime certificate");
  L=semiproducts(p,c-1);
  check(#L==#W,"missing smaller candidates");
  for(j=1,#L,
    check(L[j][1]==W[j][1],"candidate order/coverage");
    check_witness(Q+W[j][1],W[j][2])
  );
  1
};

compute_row(n)={
  my(Q=prod(i=1,n,prime(i)),p=prime(n+1),cap,old=0,L,W=List(),N,C,V,row,path,fd,start=getwalltime());
  for(round=1,4,
    cap=min(2^round*p^2,p^3-1);
    L=semiproducts(p,cap);
    for(j=1,#L,
      if(L[j][1]<=old,next);
      N=Q+L[j][1];
      V=composite_witness(N);
      if(#V,
        check_witness(N,V);listput(W,[L[j][1],V])
      ,
        setrand(100000+n);
        print("CERTIFY n=",n," c=",L[j][1]," digits=",#digits(N));
        C=primecert(N);
        check(C!=0&&primecertisvalid(C),"unresolved candidate primality");
        row=[n,p,L[j][1],L[j][2],L[j][3],Q,C,Vec(W)];
        verify_row(row);
        path=Str(PRIMORIAL_CERTDIR,"/row-",n,".gp");
        fd=fileopen(path,"w");filewrite(fd,Str(row));fileclose(fd);
        check(read(path)==row,"certificate round trip");
        print("EXACT n=",n," p_next=",p," a=",row[3]," factors=",row[4],"*",row[5],
          " smaller=",#W," ecpp_steps=",#C," milliseconds=",getwalltime()-start);
        return(row)
      )
    );
    old=cap;
    if(cap==p^3-1,break)
  );
  error(Str("No certified witness in documented finite search window at n=",n))
};

small_checks()={
  my(Q,p,cap,best,L,semi);
  for(n=0,10,
    Q=prod(i=1,n,prime(i));p=prime(n+1);cap=p^3-1;best=0;semi=0;
    forcomposite(c=4,cap,if(isprime(Q+c),best=c;break));
    L=semiproducts(p,cap);
    for(j=1,#L,if(isprime(Q+L[j][1]),semi=L[j][1];break));
    check(best>0&&best==semi,"small original-definition check")
  );
  print("SMALL_CHECKS_PASS n=0..10 (direct composite enumeration).");
};

main()={
  my(row,S=List(),start=getwalltime(),path);
  print("PARI version = ",version());
  check(0<=PRIMORIAL_FIRST&&PRIMORIAL_FIRST<=PRIMORIAL_LAST&&PRIMORIAL_LAST<=200,"range guard");
  small_checks();
  for(n=PRIMORIAL_FIRST,PRIMORIAL_LAST,
    if(PRIMORIAL_REPLAY,
      path=Str(PRIMORIAL_CERTDIR,"/row-",n,".gp");row=read(path);verify_row(row);
      check(row[1]==n,"certificate filename/index mismatch");
      print("REPLAY_PASS n=",n," a=",row[3]," smaller=",#row[8]," ecpp_steps=",#row[7])
    ,
      row=compute_row(n)
    );
    listput(S,[n,row[2],row[3],row[4],row[5],#row[8],#row[7]])
  );
  print("SUMMARY [n,p_next,a,q,r,smaller,ecpp_steps] = ",Vec(S));
  print("SUCCESS: every requested minimum and full prime certificate verified; milliseconds=",getwalltime()-start);
};

if(type(PRIMORIAL_FIRST)!="t_INT",PRIMORIAL_FIRST=135);
if(type(PRIMORIAL_LAST)!="t_INT",PRIMORIAL_LAST=160);
if(type(PRIMORIAL_REPLAY)!="t_INT",PRIMORIAL_REPLAY=0);
if(type(PRIMORIAL_CERTDIR)!="t_STR",PRIMORIAL_CERTDIR="PrimorialTermsWork");
iferr(main(),E,print("FAILURE: ",E);quit(1));
quit(0);
