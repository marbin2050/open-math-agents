\\ Exact 73-divisor slice: 36*s^4+37=73*v^2.
\\ Run: gp -f -q QuarticSeventyThree.gp
\\ Every thueinit(P,1) uses the unconditional flag.

check(c,message)=if(!c,error(message));
hom(P,r,z)=sum(j=0,4,polcoef(P,j)*r^j*z^(4-j));

main()={
  my(P=[9*x^4-216*x^3-1998*x^2-24420*x-87616,
        7173*x^4-17820*x^3+12150*x^2-8460*x-419],
     D=[8103,32412],T,M,C,S,R,g,sign,r,z,A,B,U,a,b,s,v,t,w,
     actualg,found=List(),forms=List(),calls=0,n,ds,L,cc);
  print("PARI version = ",version());
  print("Every initialization uses flag 1 (unconditional).");
  for(aa=1,7,for(bb=-aa,aa,
    if((bb^2+148)%(4*aa)==0,
      cc=(bb^2+148)/(4*aa);
      if(aa<=cc && ((aa!=cc && abs(bb)!=aa)||bb>=0),
        listput(forms,[aa,bb,cc])
      )
    )
  ));
  check(Vec(forms)==[[1,0,37],[2,2,19]],"reduced forms of discriminant -148");
  check(qfbclassno(-148)==2,"class number crosscheck");
  print("Reduced forms of discriminant -148 = ",Vec(forms));
  check(kronecker(2,37)==-1 && kronecker(-2,37)==-1,"H=2 exclusion");
  for(i=1,2,
    if(i==1,
      A=-3*x^2-111; B=6*x+37; U=3*x^2+37*x-111,
      A=63*x^2-90*x+11; B=6*(x^2+1); U=-45*x^2-52*x+45
    );
    check(A^2+12*A*B-37*B^2==P[i],"form expansion");
    check(3*A^2-37*A*B-111*B^2==if(i==1,3*U^2,-3*U^2),"conic identity");
    if(i==1,
      L=6*x+37;
      check(12*A+L^2-74*L==-2701,"positive gcd identity"),
      L=45*x+26;
      check(A==63*(x^2+1)-2*L,"negative linear identity");
      check(2025*(x^2+1)==L^2-52*L+2701,"negative gcd identity")
    );
    check(polisirreducible(P[i]),"irreducibility");
    T=thueinit(P[i],1);
    C=pollead(P[i]);M=C^3*subst(P[i],x,x/C);
    check(pollead(M)==1 && denominator(M)==1,"monic integral transform");
    check(subst(M,x,C*x)==C^3*P[i],"monic transform identity");
    M=thueinit(M,1);
    fordiv(D[i],g,
      forstep(sign=-1,1,2,
        S=thue(T,sign*g^2); calls++;
        R=thue(M,C^3*sign*g^2);
        R=apply(y->[y[1]/C,y[2]],select(y->y[1]%C==0,R));
        check(Set(S)==Set(R),"direct/monic disagreement");
        if(#S,print("form = ",i,"; g = ",g,"; sign = ",sign,"; solutions = ",S));
        for(j=1,#S,
          r=S[j][1];z=S[j][2];
          check(hom(P[i],r,z)==sign*g^2,"homogeneous substitution");
          if(i==1,
            A=-3*r^2-111*z^2; B=6*r*z+37*z^2; U=3*r^2+37*r*z-111*z^2,
            A=63*r^2-90*r*z+11*z^2; B=6*(r^2+z^2); U=-45*r^2-52*r*z+45*z^2
          );
          actualg=gcd(A,B);
          if(gcd(r,z)==1 && actualg==g && U%g==0,
            a=A/g;b=B/g;s=abs(U/g);v=a^2+37*b^2;t=6*s;w=6*v;
            check(a^2+12*a*b-37*b^2==sign,"imaginary coefficient");
            check(36*s^4+37==73*v^2,"reduced equation");
            check(t^4+1332==73*w^2,"original equation");
            listput(found,[t,w]);
            print("  recovered [a,b,s,v,t,w] = ",[a,b,s,v,t,w]);
            n=4*t^4-1;ds=divisors(n);
            print("  normalized n = ",n,"; factorization = ",factor(n),
              "; full P = ",vecprod(vector(#ds,k,issquare(ds[k]+n/ds[k]))))
          ,
            print("  discarded: gcd(r,z)=",gcd(r,z)," actualg=",actualg," Umodg=",U%g)
          )
        )
      )
    )
  );
  print("RECOVERED_POSITIVE_PAIRS = ",Set(Vec(found)));
  check(Set(Vec(found))==[[6,6]],"final classification");
  check(isprime(71) && isprime(73),"factor primes");
  print("SUCCESS: ",calls," direct Thue equations and ",calls," monic crosschecks completed.");
};
iferr(main(),E,print("FAILURE: ",E);quit(1));
quit(0);
