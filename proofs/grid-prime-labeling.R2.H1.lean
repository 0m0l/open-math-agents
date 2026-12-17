import OMAReductions.R_grid_prime_labeling_R2
-- Credit: @vavo. Large grids and column labeling lemmas adapted from passhatk in #170862.
namespace GridPrimeT4
open OMA.S_grid_prime_labeling
lemma O {P:Prop} (h:P:=by omega):P:=h
abbrev Ev (n:ℕ):=Fin n ≃ Fin n
abbrev Z:=ZMod
abbrev Fx:=@Fin.ext
lemma mm (m a b:ℕ) (h:a<=b:=by omega):a*m<=b*m:=Nat.mul_le_mul_right m h
lemma fv {n:ℕ} {a b:Fin n} (h:a=b):a.1=b.1:=congrArg Fin.val h
lemma mo {a b:ℕ} (h:a < b:=by omega):a%b=a:=Nat.mod_eq_of_lt h
abbrev Meq:=@Nat.mod_eq_of_lt
abbrev Nmc:=@Nat.mul_comm
abbrev Nal:=@Nat.add_mod_left
abbrev Ncs:=@Nat.cast_sub
abbrev Nca:=@Nat.cast_add
abbrev Nc1:=@Nat.cast_one
abbrev Ncc:=@Nat.coprime_comm
abbrev Zwlt:=@ZMod.val_lt
abbrev ZnC:=@ZMod.natCast_self
abbrev Ziu:=@ZMod.isUnit_iff_coprime
abbrev Nnd:=@Nat.not_dvd_of_pos_of_lt
def J (m n:ℕ):Prop:=∃ f:Fin m × Fin n ≃ Fin (m*n),∀ p q:Fin m × Fin n,gridAdj m n p q->Nat.Coprime ((f p:ℕ)+1) ((f q:ℕ)+1)
noncomputable def K3 {A:Type*} [Fintype A] (f:A->A) (h:Function.Injective f):A ≃ A:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h,rfl⟩)
noncomputable def Mm {m n:ℕ} (f:Fin m × Fin n->Fin (m*n)) (h:Function.Injective f):Fin m × Fin n ≃ Fin (m*n):=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h,by simp⟩)
lemma C (m:ℕ) {a b:ℕ} (h:a<=b):a*m<=b*m:=Nat.mul_le_mul_right m h
def F (m u v:ℕ):Prop:=Nat.Prime ((u+v+1)*m+1)
lemma Qu {a b p:ℕ} (e:Nat.Prime p) (y:0 < a) (r:a < p) (w:a+b=p):Nat.Coprime a b:=by
 have v:=Ncc.mp (e.coprime_iff_not_dvd.mpr fun z=>by have:=Nat.le_of_dvd y z;omega);rw[Nat.coprime_iff_gcd_eq_one] at v ⊢;exact Nat.eq_one_of_dvd_one (v ▸ Nat.dvd_gcd (Nat.gcd_dvd_left a b) (w ▸ dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)))
lemma Kr {a b m:ℕ} (v:0 < m) (w:b < m):(a*m+b)/m=a:=by rw[Nmc a m,Nat.mul_add_div v,Nat.div_eq_of_lt w,add_zero]
lemma Qi {a b m:ℕ} (v:b < m):(a*m+b)%m=b:=by rw[Nmc a m,Nat.mul_add_mod,Meq v]
lemma Q7 (x y N:ℕ) (_:x < N) (v:y < N):(x+1+(y+(N-1-x)))%N=y:=by rw[show x+1+(y+(N-1-x))=N+y by omega,Nal,Meq v]
lemma K4 {m n:ℕ} (hm:1<=m) (_:1<=n) (v:Ev n) (L:∀ j:ℕ,(A:j+1 < n)->F m (v ⟨j,O⟩).1 (v ⟨j+1,A⟩).1):J m n:=by
 let z:Fin m->Fin n->ℕ:=fun i j=>if j.1%2=0 then i.1 else m-1-i.1;have k:∀ i j,z i j < m:=fun i j=>by dsimp[z];split_ifs <;> omega
 let y:Fin m × Fin n->Fin (m*n):=fun p=>⟨(v p.2:ℕ)*m+z p.1 p.2,by have g:=C m (v p.2).isLt;have:=k p.1 p.2;rw[Nat.succ_eq_add_one,Nat.add_mul,one_mul,Nmc n m] at g;omega⟩;refine ⟨Mm y fun p q c=>?_,fun p q c=>?_⟩
 . have P:(v p.2:ℕ)*m+z p.1 p.2=(v q.2:ℕ)*m+z q.1 q.2:=fv c;have X:(v p.2:ℕ)=(v q.2:ℕ):=(by rw[<- Kr (a:=(v p.2:ℕ)) O (k p.1 p.2),P,Kr (a:=(v q.2:ℕ)) O (k q.1 q.2)]);have l:=v.injective (Fx X);have t:z p.1 p.2=z q.1 q.2:=by rw[X] at P;omega
   rw[l] at t;dsimp[z] at t;exact Prod.ext (Fx (by split_ifs at t <;> omega)) l
 . dsimp[Mm];rcases c with ⟨e,r⟩ | ⟨r,e⟩
   . have f:∀ w s:Fin n,w.1+1=s.1->Nat.Coprime ((y (p.1,w):ℕ)+1) ((y (p.1,s):ℕ)+1):=fun w s A=>by
      have hp:=L w.1 O;dsimp[F] at hp;have g:(⟨w.1,O⟩:Fin n)=w:=Fx rfl;have h2:(⟨w.1+1,O⟩:Fin n)=s:=Fx A;have x:((y (p.1,w):ℕ)+1)+((y (p.1,s):ℕ)+1)=((v ⟨w.1,O⟩:ℕ)+(v ⟨w.1+1,O⟩:ℕ)+1)*m+1:=by
       rw[g,h2];dsimp[y,z];have:p.1.1<=m-1:=O;by_cases u:w.1%2=0 <;> [rw[if_pos u,if_neg (O:s.1%2 ≠ 0)];rw[if_neg u,if_pos (O:s.1%2=0)]] <;> rw[Nat.add_mul,Nat.add_mul,one_mul] <;> omega
      have G:(y (p.1,w):ℕ)+1 < ((v ⟨w.1,O⟩:ℕ)+(v ⟨w.1+1,O⟩:ℕ)+1)*m+1:=by
       rw[g];dsimp[y];have:=k p.1 w;have u0:=mm m ((v w:ℕ)+1) ((v w:ℕ)+(v ⟨w.1+1,O⟩:ℕ)+1);rw[Nat.add_mul,one_mul] at u0;omega
      exact Qu hp (Nat.succ_pos _) G x
     rcases r with h | h <;> [rw[show q=(p.1,q.2) from Prod.ext e.symm rfl];(rw[show q=(p.1,q.2) from Prod.ext e.symm rfl,Ncc])] <;> [exact f p.2 q.2 h;exact f q.2 p.2 h]
   . have f:∀ d b:Fin m,d.1+1=b.1->Nat.Coprime ((y (d,p.2):ℕ)+1) ((y (b,p.2):ℕ)+1):=fun d b _=>by
      dsimp[y,z];split_ifs
      . rw[(O:(v p.2:ℕ)*m+b.1+1=((v p.2:ℕ)*m+d.1+1)+1)];exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      . rw[show (v p.2:ℕ)*m+(m-1-d.1)+1=((v p.2:ℕ)*m+(m-1-b.1)+1)+1 by omega,Ncc];exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
     rcases e with h | h <;> [rw[show q=(q.1,p.2) from Prod.ext rfl r.symm];(rw[show q=(q.1,p.2) from Prod.ext rfl r.symm,Ncc])] <;> [exact f p.1 q.1 h;exact f q.1 p.1 h]
lemma U {k:ℕ} [NeZero k] {x y:ℕ}:(x:Z k)=y ↔ x%k=y%k:=ZMod.natCast_eq_natCast_iff' x y k
def V (n c:ℕ):ℕ:=if c%2=1 then (c-1)/2 else (n+c-1)/2
lemma Md {n c:ℕ} (_:1<=n) (hc:c < n):V n c < n:=by dsimp[V];split_ifs <;> omega
lemma Mx (n c:ℕ) (y:n%2=1 ∨ c%2=1) (_:1<=n) (w:c < n):(2:Z n)*(V n c:Z n)=c-1:=by
 dsimp[V];split_ifs with hc
 . have v:=congrArg (Nat.cast:ℕ->Z n) (show 2*((c-1)/2)=c-1 by omega);push_cast at v;rwa[Ncs (O:1<=c),Nc1] at v
 . have v:=congrArg (Nat.cast:ℕ->Z n) (show 2*((n+c-1)/2)=n+c-1 by omega);push_cast at v;rwa[Ncs (O:1<=n+c),Nca,ZnC,zero_add,Nc1] at v
def Ml (m n c:ℕ):Prop:=if c=0 then Nat.Prime (n*m+1) else Nat.Prime (c*m+1)/\Nat.Prime ((n+c)*m+1)
lemma My (n u v:ℕ) [NeZero n] (hu:u < n) (hv:v < n) (w:v%2=1):-((u/2:ℕ):Z n) ≠ (((v+1)/2:ℕ):Z n):=fun h=>by
 have:=Nat.le_of_dvd O ((ZMod.natCast_eq_zero_iff (u/2+(v+1)/2) n).mp (by push_cast;linear_combination -h));omega

-- Alternate two reflections. For even width, start at the fixed point of the odd offset.
lemma reflect (n a b:ℕ) (hn3:3≤n) (ha0:a<n) (A:b<n) (u2:n%2=1 ∨ a%2=1)
    (u5:Nat.Coprime (n+b-a) n) (ha:Ml 4 n a) (hb:Ml 4 n b):J 4 n:=by
 have:NeZero n:=⟨by omega⟩;let d:=n+b-a;let p:ℕ->Z n:=fun j=>if j%2=0 then -((j/2:ℕ):Z n) else (((j+1)/2:ℕ):Z n);let z:ℕ->Z n:=fun j=>(V n a:Z n)+p j*(d:Z n);let e:Fin n->Fin n:=fun j=>⟨(z j.1).val,Zwlt _⟩;have L:=(Ziu d n).mpr u5;let l:=K3 e fun f i g=>by
  have w:=L.mul_right_cancel (add_left_cancel (ZMod.val_injective n (fv g):z f.1=z i.1));dsimp[p] at w;by_cases G:f.1%2=0 <;> by_cases q:i.1%2=0
  . rw[if_pos G,if_pos q] at w;have k:=U.mp (neg_inj.mp w);rw[mo,mo] at k;exact Fx O
  . rw[if_pos G,if_neg q] at w;exact absurd w (My n f.1 i.1 f.isLt i.isLt O)
  . rw[if_neg G,if_pos q] at w;exact absurd w.symm (My n i.1 f.1 i.isLt f.isLt O)
  . rw[if_neg G,if_neg q] at w;have k:=U.mp w;have:=f.isLt;have:=i.isLt;rw[mo,mo] at k;exact Fx O
 have x:=Mx n a u2 O O
 have hd:(d:Z n)=b-a:=by simp[d,Ncs (O:a≤n+b)]
 apply K4 O O l
 intro j g
 . have X:∀ c < n,Ml 4 n c->∀ u v,u < n->v < n->((u+v+1:ℕ):Z n)=c->F 4 u v:=fun c u7 r u v hu hv P=>by
    have k:=U.mp P;rw[Meq u7] at k;have y:=(Nat.div_add_mod (u+v+1) n).symm;rw[k] at y;have hq:(u+v+1)/n < 2:=Nat.div_lt_of_lt_mul O;dsimp[F];dsimp[Ml] at r;by_cases u0:(u+v+1)/n=0
    . rw[u0,mul_zero,zero_add] at y;by_cases s:c=0;subst s;omega;rw[if_neg s] at r;rw[y];exact r.1
    . have u9:(u+v+1)/n=1:=Nat.le_antisymm (Nat.le_of_lt_succ hq) (Nat.pos_of_ne_zero u0);rw[u9,mul_one] at y;by_cases s:c=0;subst s;rw[if_pos rfl] at r;rwa[y,add_zero];rw[if_neg s] at r;rw[y];exact r.2
   have u3:((e ⟨j,O⟩:ℕ):Z n)=z j:=ZMod.natCast_zmod_val _;have u1:((e ⟨j+1,g⟩:ℕ):Z n)=z (j+1):=ZMod.natCast_zmod_val _;by_cases u4:j%2=0
   . refine X b A hb _ _ (Zwlt _) (Zwlt _) ?_;change (((e ⟨j,O⟩:ℕ)+(e ⟨j+1,g⟩:ℕ)+1:ℕ):Z n)=b;push_cast;rw[u3,u1];dsimp[z,p];rw[if_pos u4,if_neg (by omega:(j+1)%2 ≠ 0),show (j+1+1)/2=j/2+1 by omega];push_cast;linear_combination x+hd
   . refine X a O ha _ _ (Zwlt _) (Zwlt _) ?_;change (((e ⟨j,O⟩:ℕ)+(e ⟨j+1,g⟩:ℕ)+1:ℕ):Z n)=a;push_cast;rw[u3,u1];dsimp[z,p];rw[if_neg u4,if_pos (by omega:(j+1)%2=0)];linear_combination x

def testPrime (p:ℕ):Bool:=
 if p≤163 then 2≤p && p.minFac==p else p≤26200 && p.gcd (Nat.factorial 163)==1
lemma primeSound (p:ℕ) (h:testPrime p=true):p.Prime:=by
 unfold testPrime at h
 split at h
 · simpa [Nat.prime_def_minFac] using h
 simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
 by_contra he
 have hs:=Nat.minFac_sq_le_self (by omega : 0<p) he
 have hl:p.minFac≤163:=by nlinarith [h.1]
 have hp:=Nat.minFac_prime (by omega : p≠1)
 have hd:=Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hp.pos hl)
 rw [h.2] at hd
 exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
def good (n a:ℕ):Bool:=(a==0 || testPrime (4*a+1)) && testPrime (4*(n+a)+1)
lemma goodSound {n a:ℕ} (h:good n a=true):Ml 4 n a:=by
 simp only [good,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
 unfold Ml
 split
 · subst a
   simpa [Nat.mul_comm] using primeSound _ h.2
 · exact ⟨by simpa [Nat.mul_comm] using primeSound _ (h.1.resolve_left (by assumption)),
     by simpa [Nat.mul_comm] using primeSound _ h.2⟩
def offsets : ℕ := 0xb10528c2499002645a960b238448b0921c00871d1cc0873279c00e70349b06069091a40669001a4ae661e19812660b19024642718c60630c18c24630798c00630e18432610b184cc5d27174785d18174305d091741a5d04974025d0017432584815ca8571e15c24570795c14570195c02570015c4e540d9502454009508c4f1d13c444f0b13c144f0213c604e09138124e01938004e2312474491112438490b1240e49021247446189184a460c918144600918e44533114a845271147245181145a451391438450d91430450b11424450791412450391406450011474431290c44430e10c32430b10c24430510c08430090c74401890056401290038400c9001440021000240138f0243c078f0123c038f0083c018f0003c188e8563a128e8443a0e0e82c3a068e8143a038e8083a8d0e4a8391e0e47439180e44e39110e438390d8e43039090e41e39068e41439048e40e39020e40639008e40039380c4b031270c48c311d0c45631138c44a31110c438310c8c430310b0c42431068c41431048c40e31020c40631008c40031168c04e300d8c032300c0c02430078c01a30050c01230020c00630008c00030360b4c82d270b48c2d200b4742d180b44e2d110b4382d0d8b4302d0b0b4242d078b4142d048b40e2d020b4062d008b4002d270ac802b1d0ac4a2b110ac382b0c8ac302b0b0ac242b068ac142b048ac0e2b020ac022b000acd8273309ca8272709c80271e09c74271809c44270e09c36270c89c30270b09c24270789c1a270509c12270389c08270189c02270009cc8252309480251e09474251809444250e09432250c0942c25090941e25068941425048940e250209406250089400250e08832220c0882c22068881422048880e220208806220088800220d870321c0c0702c1c06870141c048700e1c02070061c00870001c5406ccc1b2a06c9c1b1e06c741b1806c441b0e06c321b0c06c2c1b0906c1e1b0686c141b0486c0e1b0206c061b0086c001b410648c192006474191806444190e06430190b0642419078641a19050641219038640819018640219000642c18090601e18068601418048600e18020600618008600018090581e16068581416048580e16020580616008580016078481a120504812120384808120184802120004a400f5403d2c0f3603ccc0f2a03c9c0f2003c780f1d03c600f1103c380f0c03c2c0f0903c1a0f0503c120f0383c080f0183c020f0003dac0d4d035040d38034c80d2c0349c0d23034800d1d034600d11034380d0c0342c0d09034140d048340e0d02034060d00834000d048280e0a02028060a00828000a750252c0939024cc092a0249c092302480091e02474091802444090e02430090b0242409050240e090202406090082400093801cc8072c01ca8072701c8c072001c78071d01c60071101c38070c01c2c070901c14070201c06070081c00070181002040001150034b00cd8033300cb0032a00c9c032000c78031d00c60031100c38030c00c2c030900c14030200c02030000d1c0141004e00132004b0012300480011e00474011800444010e00430010b0042401050040801000040000
def codes : ℕ := 0x83505d011c613393c9162faa8f9771d2018f127e5f56c7c0bd705e09b5520a9d2442a00ad618169ed582e6191cab0f4a1753804f704c7fbe7f8a8b6491600a5616169f8be2e38818c0171381e8a2f8b918a805d096850846f0b512482c0811860840d1324e3bade92616c1f9cab1ddbcdb4fd5dbd53d00cb32ec8f6a040ef7a982490e338c64184e0dbf062e819c00ee8e2a2a8f80202e48545a87210b91c433033cb40d38811a6c3460c3da454c118a807b59f1a680f20cf88482ac98285d099d1a8262146a572c4c8f8eeb9399871479b248d1d1e734c0b4075206b0ec3d10cf7045770644e11850a8504e2b0b7ec482c1c402034585451e900808801514324582d1f10cb0171380f3a2a14110ac2d5d010b01920981862a2d8f828eb09804562014aa87c062f070b320520a8b6442a0091204168644e03528c4ae3e0081d3c1514214582d4710c57112f974e2092f04c7ead098113219138157e2a140f8282d09904b017209811c7777918f12152169267968009121816864822e6291cc03e008225015759c5151d20104ab1315008ec1616ae8020309854ae133919c80436b11854053b05850792e0b5224515e79285d629e8bcc5563ba630b4cf44e4b17faf5b50f5f476571e7349976f509d8ef61780c847d2c9104dfd5c398d2b43e0083c8015a69ecb40a3b058aec3b38d54845c8b0d6068851e926fd008082615168704e0381058ae503b8ee0a61711e63862449e962194dacd8ac76c0f93ab4b12f5ce710084080151444854021f0045017148b6862a15910ac5d5d010bc131fab5162f4c8f8eab1201695084163ac7c065585c82ee38c1dde1713821742f758660030618c6343e5d9911674bea111b964729d26ba0a2a8e6bd6a30c5403b2858bafd0083426152b84ec2302010d5a461501cec164a9e52033389153017139b13818698651e3c9891d30492a03a0c1b69a11240a44874ae1c4f8de604c6b1251e0dd30752afd450f426414c0784e12508a8503e0a0b4e6412c1c47e60099d1ae191383cec2a14110ac2d38914b01720981867abb918eef662985e47e6cac5120154090534d840d1c0492cbba4d1077870e923a20bf183e008153c15552017c321f004aa2114974e201159105390bf67cbc191380d862f2e8f8e4304f1055a855f1887c77e808d192038ce9e44413823ce18698f9fc3c45968aa80161751c7715ae8291739ca4bcc3212b47c046b84ce5bf398bdcc445f3ca8063541ecb91744804561714d42603a2f118b3be5d0123682138165c2f550f976304f18d5a715d9902674cb87119c23b29d26442b00ad05a141e5522d61914b0fd0080d3c15143345802a405851f20a0b426412c05c8460958a8b63e00808e615169e454034705851712e0b548b02c30daa60d21e8b7a054aaa14c74b3f4020394054bb26390c880437173e54621f1dde81746558e201c785c52aab5b11a87b2a00d121a2e8825235528bea04fe51893806ca0711956970a926492b2aad45a15b2da002448745a1e208ba8a2a2a940ac5dcc81156131fd4116314c938540750859a683820c12354717c802074f05450c5160b47c432c08c8260a19f5ae4447fc78c5a499ec28aa45af557d11fc68812971ae8e4f620401d3d10a45c80f355c1885503b454b72e2e640e204ba85c4e0385060ba3e0081d78152b9fb36621f10d5a1c46190e27f8e84d14b4942f5b046502e11c5a68a00b8eb48c31c0c34bbba10a72db15531798bc7650d70d42fc06570804e07a40a8504b2a00a9263169fa9e2e44934c02346196d42f790f914b1f518d6283502cd1cf773bf4020839855beba7f0d426012a8644e021f1dc5a44208bb0645300f8e467459d2f27b150147c164a84d3a32398a8aa44161760477701ec7eee39c0133060083880151431454023b0585b601f8b826012a85c4e025f8a851302c8b584c72c1e5da60831e9af6a4901538044a8713eb193004aa1c14975fa097004c7eee09c013213392d8802f900fa4f532018dcc715dbd48100d830c54081f05b0e13800dce6418d110540d5f85850710a0b4e64115cb8585d509dc56c52fec585922f5a5b80393010ba13390c1782a2a92c585d1f1dd561c20c6923374c91134b498169a27b53809861a16e647e2e4f2d4c0ba394842677cb88119533b0c562445101f965a141e54e02448605a131f8b93c2a2a8f80202098045024148b4ec432c110b20338810ba793a0c1862f4c118a8056298d54806801d121b2b84d3a334f0a8aa4916176565a159f8b40248bdc5b064900ed4182bb155e305d0195a234618b3206588804e07c28e52a3e4e8cd16416b20e026b4740dbaba00808e61516b0c842e1f10cc0193a19ce2016e84c28eb9f0c556461500d1c162edc8f03348ac1c4c383989380154064531798cc92c492cab770c877890e9b6a20be424b963ca6063aa9f9b79544807562114d35380b760784e03e887cba213a0e2882fa80fba462099d35a20467751c36fa93cb4b452089a6796803708182bc225e3c4f1d2a0ba451c08074f2ced1ab63b30127062d00a5a1816cb802035e054afa0150457e43145c4b82d82804561714976682a15918acaa5d010bc130080d16152e92cea305090d5a715d98826747a04d15212029d264615008ec16141e4b82d38914b0130080d3c152e8f8020520054507e160b4ec432c418b4035206050c3548b574042c0644e03b58a8504b2b0b6dc61159c4285d099d0bc1c1380d422a140f8282d39904b0791500d1c162ec20b4074e0045017148b678452c064b260850a8b63e0a2a826046a07082ad470a8b6512b3d54861701e5aaee448195c194d4818a2fc612e59539e019e8205eed20c2a8b13ca8029816850710a0b5164115ea0585d509dcbcba1fef826044c84ce4b1200bdb4465f76cec63731c576f509c024417138207c0114064522d6111cb0442c9820c7aa89ed240a52a9c50ba0a0b426412c0708460810a8b64b2b3ae5a61d91c47ead45af4b7260080880151432c582d3b10cb1692d00ce2042e84c02055e054ae46150157e162ba0d203248920ab694a176107a4b31558ad98b1cb7a56f3aec0046a43c82eeb70c55c4b3bbd6925ac31fa991744ce156204bd4139708d8784fc0f40bdd64f2a0173c5a141c40202098545a20208b9422a2a93cac02e59845a79708bb0845303f4e4644f1d1a2ce163ac7c064b04c7eb339af5ae443ac8656617b1ee08f23881a3e175ec82d52fbe91a83578568b1688866625d6dbe435240c8429c50cc690b6924a2c789b803e73e4bafd390dc26012a84c285d201dc564e167c0ec6a2f1e4bead48b11dff3490158a18142e8282d5e104b1d11f980807477c50eb571f011e41300814e6155511054075f858ae71b08cc26012a85c525d509dd2c462c80d845a141e4282d09904b0191380d42162e92cee329e01130174f98a0c2a54118ad4d4e004567e14aa912c82f04c7f1a4f0bdc63e00bc88015551f97c323b10d5ac32d01d481875b0d6033a391530fd4e9a57874903f4020e098045020148b4ec2a15910ac5d969e8bc791fbb917004ce80540550ac954cb608c20a482af55bc5d9a1e857085480a621a144d402029f0545bd8210ba0443305c4f062cea0527e90a2a826064b06484ad1f301ae13393d826047b04c02052005554465f0c8ec43a81e6855b489eaf6c3490318a18142e8282d09904b01c20982042a2d940aceb7e8112c131fac5163157118ea0750859becbea0c122487766402077f8562eba450cc26414c0713e6d3b1de404447f04e2097204d3afa45af72a3e0082880151421054023b0585be91f8b8e6412ab0c585d5f9dc57302d008e2061685c822eb70a8aa3e0a175785a159f858eb4740c576f2fab4e2042f04c7f50098115c13393c8805a5414459171f019561720d58e2012d85c4e024e0105a19208b98631300f80207458569a80468c11c434c2e93ab3099d24017467d2ca2a6ecc0acaa6131da8711fc69172971cc0ea0c5f85b20ccb38d65a4856da5b8077e8630e1913822621a2b925443bde1f5ac71451b426014987852aa1f004561c14aab3a362f110b2ee44811c613008151615550f8020509854ae845e8c8ec2a2a910ac5d521e92c790080c26152e84c020f20054ae4bb20c0ec43569c520f5399d3270615021421814314b402610685be0708badc452ac214e02850685b261f8ba504130694540781059a760450c0e6414c7545407ce06051a02e0b584472c7447e60dc9d1afe1150297e164af3946059686cafd10081dfe152bf78020820054afec480e0ec434c7e1466b829e9b1f3582e578bd6c7dd3ab6202f5cffa0083080156ffca7afb09906ec179f9bcec77c71111f5f615b2f079538398618147e8282d09904b01c209807c012d8705317828bd2c3e1fab4260657064e9dd470bef44b2a01538065505d7a32449163419949958a2a748f829bd09d8e30130080c80151412c54023b0585a711f8b8e6412ac18585d1f1dd2c191380d84312e8f8e4327f915ac71939888074544d458eb3b29c56c32fab60ac42f5a54e035d060ba13390c1782f2a940585d1f004561e14d40e20b2f05c4e03980bcba7b3b8c18661711c57662459d2aaba0081c801514338582d3b10cb1062f983be7a2dbf428eb098129c131fab4803157144eb563b169ba792e3ad230755e792f1a62cbe36ba3955c2604ac0784e058105a2e4b600ca0a66c41c7866509805d21914ec5422a158f828ad39af4bc791500d1c162ebf4e430099055a175e9887c77ee065195638805264414aaa5cc46a118a8035296850844900912041684c7e2e7f904c04f1501e56774ac34b40548bccaf06530ca8a452aae8285d5e1d057600a2a880bd2f44884ad1f471ae1300814e6155511054055f90c507b2d009221a1471c282d4f10456c5150097e1616f88b4039686caefd390c1fe7456c991462201d127d7162a87c011585c4e023880450130a0b578412c0f8020320054ba833a8c0ec434c2e93a62399d1b4c31501d7e16143f40202098545a171380e042a14118ac2d61184b0798c981127a4c864e8b3628bdb03e00ac42615550717a324710dc43e0082026011405c522d470a856462b175485a159e40202458545b30210b9424330334f062e3811cc13453d5fe2a4991854021f3005a7e208b8e2483004ce46b4f1eab44646c751c63589f946b348a9da2c34900938181684c7e2e09904c013391a48074d79411f533b18d627951acce2c4bc85c4e08628a8503e008097815169c47e2e2010cc0fd391b426014985c52aa1f004561714aa984c42f110b2ee44811c67b3a3c94a2f8f945811d9816950710a57917637643485f950d99dec92d032871c8bcba6630b79155afd631917874f7c9915c12052927a7162a8ecc015d800202398545beb210b97e4330664e46209805501714d4e04314b118b2ad38b1dae79138225c2f758f802054f0545080150091c1616fb0be2e38804aa17149764c044b06482ad5d0193213392cd162f7392ec8f24718dcc82623d522a78b30d29174e4bdd8191380d741a2e84ce4359f0bea084150151c16c39c514323990530c3150207c16698644e0d61068ae44510efb2456b1ed4e12448692a23460d660a72a924ac5d7e804562114bad130e2f07082adeb0bdae523bc76de5a5420128eb52ac956cc4bc6939387784c020809855d620800c3a6435693d80644899b1a714565916a749b145802508585bda2d00f061b2bbf4020d7f854aefd0081480152bcd51a323b10d3169519960a7a49da54e02988605b990080d781514664282d09904b0131f980802a2d91058aa1f0112c7920ab5223157110eef562ac2427193bc826015404c2917204a630491500c7c162e9e4e837488be34442a0158a18551ed4e0744868ae1e4f8cd38486b08118689a0a9264947aaa5c666a1f9240352b28bacb4902938042b84f9062cd1055a501501f04164aa09203348c9531264e9b93c7473ae8020e200545173160b4ec432c418b40382860512e548b574042c0644e03e28a850512b0b6dc5a159c4285d099d0bc1c1380d422a14124ac2d38810b0171380ed22a14118ac2d62984b0866a982887d5778d35564e011c8134eac650316d0f97720204a6427193bd82700ac05e01241f0062c1713808e218169104e0361860ae3e390d51674c420c54051f004501c148b5483a2c110b260931e9ae130084116154a8f93a302010caa80161747c777004c7eee39c013244150307c166984c020539854ae3e0081c80152b9ec54083b058afcc480dd48454c30d6069851e9a3300a2a826bd6a0704e03810a850532e0b60a612c1c47e60459d15d6a1501c7c0114078522db40c4b0442a00f46182e9ed5e334481130134e98826746d0804e07810592a4b510cd224c6b1e6b267529ea2cba0a3ac26011587852aadd0a8564f2b534e2011584c0202098545a19208b9422a2a93ca802489845a711f8b82641300644e071f1dda649460c286314c0f93a6445969a2710a45c27294b07082ee3b301ae442d02a0a616f9e68c304481b10195e9918a7cd8144a808a416850710a0b5164115c34585d509dc56c92d00a875216e640203b1054aefd0081480152bced1a621f004aa171380a0a2a14110ac2d98914b07b56181867c2dea928ebb72c12ccb6aac5fa06570704e079300450130a0b426412c12c4e0347058ba4b3b8cd225a2a9c4285d459d056c5166c542b52f330bead38811de1300815fe15551197c301f10d5a1c5e994e2017485c534d4e02d2c131fab426bda884ce9b7200beae3e00bc88015551e57c321f004aa1713809481816910a803a3860ae7b579b186472abf402024f0545aba1f8b88041305bc54083b059a706480c0e2454c04c02075e0545046150087c011404c282d09904b01721181422a2d8f80202398545a711f8b88043302e8e464201d1bac3163acece815c18beaa61310570654d35751c2f0704e03850a8504f2a00a685a141f9d42d83130b1a54b98138044cb244e05b00112a1e138174c312b8f97632cd104ab39161751c774b330bead5229cb6ba0a53426046a06482ee5f8c55c502a01e865a141e5d42d83114b16a56181387c8d84c0208bf8552a3e4e8c080432aa0054023b0585b2e2f8b8e2453005ce867b58be416a47d4d74065884d3ab3458a9a23e008088015169f8842e3b10cab692d009481816ae87e2e5e104c1260081c801569c4c54051f058ae134e8c8e62a2a91054021f0585a191380d221a2b910ee3584115ac7b5818912014984c28aa4f29c5649162aa045a15a0828ee39bc4bd0d213b942b02dae80202398545be91f8b880413042054073b059d72e48014e2452b85c4e07850a8503e0a0b57841159c4285d099d0bc241380cec162e910a83038810ae135d8c116745691854071f004501e148b4e2482c05cb2604e1e9ae7b3a3f1862f721f8a8055296850710a0b426412c04c7e60200a8b6491645c7c044b1e44e0338860ba173a0c98a2f7111acc6244819e8254dc914a2a49938acb484199a87e6aefa5d5d71bf4e4f84f3a296cb150087c011404c282d39904b0441500c7c162e84ce83039905304450189427a6d1ecb407448045017148b538452c0644e035d0045023148b512042c04c0203458545051160b51c432c1f8be6048ac95cc34901d3801140644e02a38c45a4e2c8bb4a5a2aa0de05d448112c2020ac538064c870e8b3e68a9a23e008091615169c4020320054aeba390cc26417705d18623b1dd624447acce2c46c1e53eb444b11ce137f3e13c2a6e8f828eb09c029c1c20c687c012d85c534d5216856442a009121816864822e528bcc03e391893c747a2091bb3473a1270d2d00948b516ae802039f054af303a8d57e438d43d2062cc8196213452cdfe2a4991858aa1f004567e13809221b168f802034f054ae7b150151c162bf1d14620990530171381e04164acc11e336111d30710083d1615144980202200545acb210b8ec43305a4f0673880526130a2a978315591884ad5fb01ae71393d8e7006ed8028eb0981956191380cec162e910a808b4184ae79848c186452acc12402628685ac96a8b9fa012a880525d7ebc5a8131fbba50314c8f8eab320169a2801645c7cb25584c7eee09c0236173a4847c04ac0644e053881a2e135d8c91645bb11b026547169d2710a640e6a715b0c54021f0585a131f8b826413004ce4622016950461645cec5a159e4b8aa38804561714fc138011586452eb988bcbc492a00e0c632e9c4e43052904aaba0a174807455b2454031f058ba13390cc26416b05e00625f9e9cc4647bd5230ba99c53ab409af5ea1980d6d422a6e8f80202398545a791500d1c162bbf4e435099075817461887c014986452aa610a8563e0a2b516bd2f1ec540347058bacd2d01538011405c522d7e804561914976627c2f1f8a803a2184ba710081516152bae97c30099055a1c461947c777905c4e0838804504413809861816918b22e5291cc0844902912011404c282d4f0a85649161747c772f1f882ee388113217138168a5a14118ac2d6198cb0711f98116742db305402508585acc2f8ba5af3303f40207dc855bf08150147c011404c282d39904b0441500e0416141ecb82d4891cb1991f9813c742db1458025f8585bd11f8b8e64130418540781058513000808e61516f54842ef310cab722e175847c4b7ac7eb109804b61914aa97e2f6a140a80338818ba13390c9162f8d11a54621f005501c14d58e2011585c52aa84310bc3e0080c26152e84cea302010d5a3e0098826155504d1432200a8aa44161747c01159e44e02488605a3e1f8b93c45301c4e4620980550130a3ac802a1591058ad3b300bc792d00ce2042e85ce830628bcaa462b176146355a01c35044804b61c14aaa102f6a0f8020394054ba71393d48043a85800205098045017148b47c432c05c4e0338860ba443a0e112044c04c020545854503e008088015169f8842e1f10cc01713830e2044a9111830a38c5304651191865a689c428eb0980456130a2a8802a1592459173b16856790a3ac26042f05c4e0350858ba462a015845a141e5bc2d44804561914975387c2f12482ad93011321c138160c2f550f97630099055a135d99426017488c4e023b4d85a442c8b92245301e53469529e9bac5490098aa7144e5a42da412057126e009fa041684c7e2e09904c0130081480155512c54053b05850792e0b4e2452c05c4e034e004501300809781516938842e4710cc0710081ce6154ab0d1ab15090d30c551990e2016884c28ebb1401c0461500d7e162e9c4020a39854af609e988804156b1454071f0592a13450cce6414c11140695f969a27b2e3ad12011584c28aa09af4bc19214697e2a2d924a802389845a130080d1615140f8282d09904b01c20980ec2a2d910acaa5216856795380912181684c02034f054ae4f150c07c162b84d1462398a8aa44150087c01140644e02488685a3e1f8b93c74301c4e4620980526130a2a880314b11084ad3b301ae7900820e61575bf4020520054aec51501c7c162b84d14330990530174619c7c014984c0202398545a441500d1c162b9ecb40a44810ae174618938012a8644e025d0685a131f8b91641300f8020f2005450710a0b4804115ae8285d099d0bc171380cec162e8f8e43009905ac175e9891c7a731191ef54e00526130a2a9162a1591858025085850ba0080826151685c4e0350858ae3e00814e615141e4582d1f004561914974e27c2f04c020309854ba133a0c0802a2a8f80202200545a79210b87c012a85c4e02388105a441380d74182b84ce432459d1ac3e0081426011404c282d200a85600150087c161684c0200098540013008000000

def valid (n:ℕ):Bool:=
 let w:=offsets >>> (18*((codes >>> (9*n))%512))
 let a:=w%512
 let b:=(w>>>9)%512
 6250≤n || n<3 || n==5 || n==8 || n==16 ||
 (a<n && b<n && (n%2==1 || a%2==1) && Nat.gcd (n+b-a) n==1 && good n a && good n b)
def scan : ℕ → ℕ → Bool
 | 0,i => valid i
 | d+1,i => scan d i && scan d (i+2^d)

lemma scan_ok {d i n:ℕ} (h:scan d i=true) (lo:i≤n) (hi:n < i + 2^d):valid n=true:=by
 induction d generalizing i with
 | zero => have : n=i:=by simp at hi;omega
           subst n;exact h
 | succ d ih =>
   rw [scan,Bool.and_eq_true] at h
   rw [pow_succ] at hi
   by_cases hn:n < i + 2^d
   · exact ih h.1 lo hn
   · exact ih h.2 (by omega) (by omega)
set_option maxHeartbeats 800000 in
private theorem all_ok : scan 13 0=true:=by decide +kernel

def cell (n w:ℕ) (i:Fin 4) (j:Fin n):ℕ:=(w >>> (6*(i.val*n+j.val)))%64
def fits (n w:ℕ):Bool:=
 decide (∀ i:Fin 4,∀ j:Fin n,cell n w i j<4*n ∧
   ∀ k:Fin 4,∀ l:Fin n,
    (cell n w i j=cell n w k l → i=k ∧ j=l) ∧
    ((i=k ∧ (j.val+1=l.val ∨ l.val+1=j.val) ∨ j=l ∧ (i.val+1=k.val ∨ k.val+1=i.val)) →
      (cell n w i j+1).Coprime (cell n w k l+1)))
lemma fromGrid {n:ℕ} (w:ℕ) (h:fits n w=true):J 4 n:=by
 unfold fits at h
 have r:=of_decide_eq_true h
 let f:Fin 4 × Fin n → Fin (4*n):=fun p=>⟨cell n w p.1 p.2,(r p.1 p.2).1⟩
 have hf:Function.Injective f:=by
   intro p q he
   exact Prod.ext_iff.mpr (((r p.1 p.2).2 q.1 q.2).1 (congrArg Fin.val he))
 exact ⟨Mm f hf,fun p q hp=>((r p.1 p.2).2 q.1 q.2).2 hp⟩
lemma base0:J 4 0:=fromGrid 0x0 (by decide +kernel)
lemma base1:J 4 1:=fromGrid 0xc2040 (by decide +kernel)
lemma base2:J 4 2:=fromGrid 0x1831c2101140 (by decide +kernel)
lemma base5:J 4 5:=fromGrid 0x4d02480d24461c23cc2c404e34a140 (by decide +kernel)
lemma base8:J 4 8:=fromGrid 0x60f51370720364e55274624268d5917852816cc5d07c42c0 (by decide +kernel)
lemma base16:J 4 16:=fromGrid 0xd3bf27c2fa1f42360f507203d7af66c6ea5e46264e546242db9fa5cada9d4a168d585281df8fe4cecadc4e06cc5c42c0 (by decide +kernel)

lemma small (n:ℕ) (hn:n<6250):J 4 n:=by
 have h:=scan_ok all_ok (Nat.zero_le n) (by norm_num; omega)
 unfold valid at h
 simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
 by_cases l:n<3
 · interval_cases n
   · exact base0
   · exact base1
   · exact base2
 rcases h with ((((h | h) | h) | h) | h) | ⟨⟨⟨⟨⟨ha,hb⟩,hu⟩,hg⟩,hp⟩,hq⟩
 · omega
 · omega
 · subst n;exact base5
 · subst n;exact base8
 · subst n;exact base16
 · exact reflect n _ _ (by omega) ha hb hu hg (goodSound hp) (goodSound hq)
end GridPrimeT4
namespace Sh
open OMA.S_grid_prime_labeling
open scoped Classical BigOperators
open Finset (Icc Icc_eq_empty Ico biUnion_insert card_biUnion card_biUnion_le card_bij card_empty card_eq_zero card_erase_of_mem card_filter card_image_le card_image_of_injective card_insert_le card_insert_of_notMem card_le_card card_le_card_of_injOn card_le_one card_le_univ card_pos card_powersetCard card_range card_sdiff_of_subset card_union_le card_union_of_disjoint card_univ disjoint_left empty_subset erase_subset exists_subset_card_eq filter_subset induction_on insert_eq_of_mem insert_erase inter_eq_right inter_subset_right le_max' max'_mem mem_Icc mem_Ico mem_biUnion mem_coe mem_erase mem_filter mem_image mem_image_of_mem mem_insert mem_insert_of_mem mem_insert_self mem_inter mem_map mem_powerset mem_powersetCard mem_range mem_sdiff mem_sigma mem_singleton mem_union mem_union_left mem_union_right mem_univ mul_sum nonempty_iff_ne_empty notMem_empty notMem_erase not_nonempty_iff_eq_empty prod_congr prod_const prod_div_distrib prod_dvd_prod_of_subset prod_empty prod_insert prod_inv_distrib prod_le_prod prod_le_prod' prod_le_prod_of_subset_of_one_le prod_nonneg prod_one_add prod_pos prod_pow prod_union range sdiff_disjoint sdiff_empty sdiff_subset sdiff_union_self_eq_union subset_univ sum_add_distrib sum_biUnion sum_bij sum_comm sum_congr sum_const sum_empty sum_filter sum_insert sum_ite_eq' sum_le_sum sum_le_sum_of_subset sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_range_succ sum_sigma' sum_sub_distrib union_subset univ)
open Real (add_one_le_exp exp exp_add exp_le_exp exp_log exp_nat_mul exp_neg exp_one_gt_d9 exp_one_lt_d9 exp_pos exp_sum le_sqrt le_sqrt_of_sq_le log log_div log_exp log_le_iff_le_exp log_le_log log_le_sub_one_of_pos log_mul log_nonneg log_pow log_two_gt_d9 log_two_lt_d9 log_zero lt_log_iff_exp_lt mul_self_sqrt pow_div_factorial_le_exp sq_sqrt sqrt sqrt_le_iff sqrt_le_sqrt sqrt_nonneg sqrt_pos)
open Nat (Coprime ModEq cast_ite cast_nonneg cast_one cast_prod cast_sub cast_sum cast_zero chineseRemainder descFactorial_pos descFactorial_succ div_add_mod div_mul_le_self dvd_mod_iff dvd_of_mem_primeFactors dvd_of_mod_eq_zero factorial_mul_descFactorial factorial_pos factorial_succ floor le_of_dvd lt_floor_add_one mem_primeFactors mem_primesLE mod_eq_of_lt mod_lt mod_two_eq_zero_or_one primeCounting prime_dvd_prime_iff_eq prime_of_mem_primeFactors prime_two primesLE primesLE_card_eq_primeCounting sub_add_cancel zero_le)
noncomputable section
abbrev R:=ℝ
lemma l {α} {p:α->Prop} [DecidablePred p] {s:Finset α} {a}:a∈s.filter p<->a∈s/\p a:=mem_filter
lemma z {a b c:R} (h:a<=b) (hc:0<=c):c*a<=c*b:=mul_le_mul_of_nonneg_left h hc
lemma C {α} {s t:Finset α} (h:s⊆t):s.card<=t.card:=card_le_card h
lemma O {α} [Fintype α] (x:α):x∈(univ:Finset α):=mem_univ x
lemma V {a b c:R} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma X {α} {s t:Finset α}:Disjoint s t<->∀⦃a⦄,a∈s->a∉t:=disjoint_left
lemma a0 {ι M} [AddCommMonoid M] {s t:Finset ι} {f g:ι->M} (a:s=t) (h:∀x∈t,f x=g x):∑x∈s,f x=∑x∈t,g x:=sum_congr a h
lemma a7 {α} [DecidableEq α] {s t:Finset α} {a}:a∈s\t<->a∈s/\a∉t:=mem_sdiff
lemma ab {α β} [DecidableEq β] {s:Finset α} {t:α->Finset β} {y}:y∈s.biUnion t<->∃x∈s,y∈t x:=mem_biUnion
lemma ae {n m:ℕ}:m∈range n<->m<n:=mem_range
lemma af {a b:R} (ha:0<=a) (hb:0<=b):0<=a/b:=div_nonneg ha hb
lemma ag {a b x:ℕ}:x∈Icc a b<->a<=x/\x<=b:=mem_Icc
lemma am {ι M} [AddCommMonoid M] {s:Finset ι} (b:M):∑_∈s,b=s.card•b:=sum_const b
lemma aq {α} {s t:Finset α}:s∈t.powerset<->s⊆t:=mem_powerset
lemma aB {ι} {s:Finset ι} {f:ι->R} (h:∀i∈s,0<=f i):0<=∏i∈s,f i:=prod_nonneg h
lemma aH {α β} [DecidableEq β] {s:Finset α} {f:α->β} {b}:b∈s.image f<->∃a∈s,f a=b:=mem_image
lemma b5 {a b:R} (ha:0<a) (h:a<=b):1/b<=1/a:=one_div_le_one_div_of_le ha h
def isBlack {m n:ℕ} (p:Fin m×Fin n):Bool:=(p.1.val+p.2.val)%2==0
def U_set (m n:ℕ):Finset (Fin m×Fin n):=univ.filter fun p=>isBlack p=true
def V_set (m n:ℕ):Finset (Fin m×Fin n):=univ.filter fun p=>isBlack p=false
lemma U_V_disjoint (m n:ℕ):Disjoint (U_set m n) (V_set m n):=X.mpr fun p w y=>by
 have a:=(l.mp w).2;have b:=(l.mp y).2;rw[a]at b;contradiction
lemma U_V_union (m n:ℕ):U_set m n∪V_set m n=univ:=by
 ext p;simp only[U_set,V_set,mem_union,l,O,true_and];cases isBlack p<;>simp
lemma card_filter_parity_range (a n:ℕ):((range n).filter fun j=>(a+j)%2=0).card=if a%2=0 then (n+1)/2 else n/2:=by
 induction n with
 | zero=>simp
 | succ n h=>
  rw[Finset.range_add_one,Finset.filter_insert];by_cases k:(a+n)%2=0
  · rw[if_pos k,card_insert_of_notMem (by simp),h];by_cases y:a%2=0<;>simp[y]<;>omega
  · rw[if_neg k,h];by_cases y:a%2=0<;>simp[y]<;>omega
lemma card_filter_parity_fin (a n:ℕ):(univ.filter fun j:Fin n=>(a+j.val)%2=0).card=if a%2=0 then (n+1)/2 else n/2:=by
 have y:(univ.filter fun j:Fin n=>(a+j.val)%2=0).card=((range n).filter fun j=>(a+j)%2=0).card:=
  card_bij (fun j _=>j.val) (fun j hj=>by simp only[l,O,true_and,ae] at hj ⊢;exact ⟨j.isLt,hj⟩) (fun _ _ _ _ h=>Fin.ext h) (fun j hj=>by simp only[l,ae] at hj;exact ⟨⟨j,hj.1⟩,by simpa using hj.2,rfl⟩)
 rw[y,card_filter_parity_range]
lemma sum_parity_rect (m n:ℕ):∑i:Fin m,(if i.val%2=0 then (n+1)/2 else n/2)=(m*n+1)/2:=by
 have h:∀k:ℕ,∑i∈range k,(if i%2=0 then (n+1)/2 else n/2)=(k*n+1)/2:=fun k=>by
  induction k with
  | zero=>simp
  | succ k ih=>
   rw[sum_range_succ,ih];rcases mod_two_eq_zero_or_one k with v|v<;>rcases mod_two_eq_zero_or_one n with t|t
   · rw[v,if_pos rfl];have w:k=2*(k/2):=by omega
     have y:n=2*(n/2):=by omega
     rw[w,y];ring_nf;omega
   · rw[v,if_pos rfl];have w:k=2*(k/2):=by omega
     have y:n=2*(n/2)+1:=by omega
     rw[w,y];ring_nf;omega
   · rw[v,if_neg (by omega)];have w:k=2*(k/2)+1:=by omega
     have y:n=2*(n/2):=by omega
     rw[w,y];ring_nf;omega
   · rw[v,if_neg (by omega)];have w:k=2*(k/2)+1:=by omega
     have y:n=2*(n/2)+1:=by omega
     rw[w,y];ring_nf;omega
 rw[Fin.sum_univ_eq_sum_range (fun i=>if i%2=0 then (n+1)/2 else n/2)];exact h m
lemma card_U_set (m n:ℕ):(U_set m n).card=(m*n+1)/2:=by
 let y (i:Fin m):Finset (Fin m×Fin n):=(univ.filter fun j:Fin n=>(i.val+j.val)%2=0).map ⟨fun j=>(i,j),fun _ _ h=>(Prod.mk.inj h).2⟩
 have h:U_set m n=univ.biUnion y:=by
  ext ⟨i,j⟩;simp only[U_set,isBlack,l,O,true_and,beq_iff_eq,ab,y,mem_map]
  exact ⟨fun p=>⟨i,⟨j,p,rfl⟩⟩,fun ⟨_,_,r,p⟩=>by obtain ⟨k,o⟩:=Prod.mk.inj p;cases k;cases o;exact r⟩
 rw[h,card_biUnion];simp only[y,Finset.card_map,card_filter_parity_fin,sum_parity_rect]
 intro v _ w _ s;change Disjoint (y v) (y w);rw[X];intro ⟨a,b⟩ t u;simp only[y,mem_map,l] at t u;rcases t with ⟨_,_,t⟩;rcases u with ⟨_,_,u⟩;exact s ((Prod.mk.inj t).1.trans (Prod.mk.inj u).1.symm)
lemma card_V_set (m n:ℕ):(V_set m n).card=m*n/2:=by
 have y:(U_set m n).card+(V_set m n).card=m*n:=by rw[← card_union_of_disjoint (U_V_disjoint m n),U_V_union,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
 rw[card_U_set] at y;omega
def oddLabels (N:ℕ):Finset ℕ:=(range ((N+1)/2)).image (2*·+1)
def evenLabels (N:ℕ):Finset ℕ:=(range (N/2)).image (2*·+2)
lemma card_oddLabels (N:ℕ):(oddLabels N).card=(N+1)/2:=by rw[oddLabels,card_image_of_injective _ (fun a b h=>by omega),card_range]
lemma card_evenLabels (N:ℕ):(evenLabels N).card=N/2:=by rw[evenLabels,card_image_of_injective _ (fun a b h=>by omega),card_range]
lemma mem_oddLabels_iff {N x:ℕ}:x∈oddLabels N<->1<=x/\x<=N/\x%2=1:=by simp only[oddLabels,aH,ae];exact ⟨fun ⟨k,_,h⟩=>by omega,fun ⟨_,_,_⟩=>⟨x/2,by omega,by omega⟩⟩
lemma mem_evenLabels_iff {N x:ℕ}:x∈evenLabels N<->1<=x/\x<=N/\x%2=0:=by simp only[evenLabels,aH,ae];exact ⟨fun ⟨k,_,h⟩=>by omega,fun ⟨_,_,_⟩=>⟨x/2-1,by omega,by omega⟩⟩
lemma evenLabels_disjoint_oddLabels (N:ℕ):Disjoint (evenLabels N) (oddLabels N):=X.mpr fun x e o=>by rw[mem_evenLabels_iff] at e;rw[mem_oddLabels_iff] at o;omega
lemma mem_U_set_of_isBlack {m n:ℕ} {p:Fin m×Fin n} (h:isBlack p=true):p∈U_set m n:=l.mpr ⟨O p,h⟩
lemma mem_V_set_of_isBlack_false {m n:ℕ} {p:Fin m×Fin n} (h:isBlack p=false):p∈V_set m n:=l.mpr ⟨O p,h⟩
lemma gridAdj_symm {m n:ℕ} {p q:Fin m×Fin n}:gridAdj m n p q->gridAdj m n q p:=fun h=>by
 rcases h with ⟨w,y|y⟩|⟨w,y|y⟩
 · exact .inl ⟨w.symm,.inr y⟩
 · exact .inl ⟨w.symm,.inl y⟩
 · exact .inr ⟨w.symm,.inr y⟩
 · exact .inr ⟨w.symm,.inl y⟩
lemma gridAdj_opposite_color {m n:ℕ} {p q:Fin m×Fin n} (h:gridAdj m n p q):isBlack p≠isBlack q:=by simp only[isBlack,ne_eq,beq_eq_beq];rcases h with ⟨w,y|y⟩|⟨w,y|y⟩<;>simp only[w]<;>omega
lemma grid_labeling_of_bipartite_match (m n:ℕ) (σ:V_set m n ≃ evenLabels (m*n)) (τ:U_set m n ≃ oddLabels (m*n)) (hcop:∀u:U_set m n,∀v:V_set m n,gridAdj m n u.1 v.1->Coprime (τ u).1 (σ v).1):∃f:Fin m×Fin n ≃ Fin (m*n),∀p q:Fin m×Fin n,gridAdj m n p q->Coprime ((f p:ℕ)+1) ((f q:ℕ)+1):=by
 let s:Fin m×Fin n->ℕ:=fun p=>if h:isBlack p=true then (τ ⟨p,mem_U_set_of_isBlack h⟩).1 else (σ ⟨p,mem_V_set_of_isBlack_false (Bool.eq_false_iff.mpr h)⟩).1
 have j:∀p:Fin m×Fin n,1<=s p/\s p<=m*n:=fun p=>by
  dsimp[s];split_ifs with h
  · have t:=mem_oddLabels_iff.mp (τ ⟨p,mem_U_set_of_isBlack h⟩).2;exact ⟨t.1,t.2.1⟩
  · have t:=mem_evenLabels_iff.mp (σ ⟨p,mem_V_set_of_isBlack_false (Bool.eq_false_iff.mpr h)⟩).2;exact ⟨t.1,t.2.1⟩
 let g:Fin m×Fin n->Fin (m*n):=fun p=>⟨s p-1,by have:=j p;omega⟩
 have w:∀p,(g p:ℕ)+1=s p:=fun p=>by have:=(j p).1;dsimp[g];omega
 have o:Function.Injective g:=fun p q b=>by
  have y:(g p:ℕ)+1=(g q:ℕ)+1:=by simp[b]
  rw[w p,w q] at y;dsimp[s] at y;by_cases t:isBlack p=true<;>by_cases r:isBlack q=true
  · rw[dif_pos t,dif_pos r] at y;exact congrArg Subtype.val (τ.injective (Subtype.ext y))
  · rw[dif_pos t,dif_neg r] at y;exact False.elim (X.mp (evenLabels_disjoint_oddLabels (m*n)) (σ ⟨q,mem_V_set_of_isBlack_false (Bool.eq_false_iff.mpr r)⟩).2 (y ▸ (τ ⟨p,mem_U_set_of_isBlack t⟩).2))
  · rw[dif_neg t,dif_pos r] at y;exact False.elim (X.mp (evenLabels_disjoint_oddLabels (m*n)) (σ ⟨p,mem_V_set_of_isBlack_false (Bool.eq_false_iff.mpr t)⟩).2 (y.symm ▸ (τ ⟨q,mem_U_set_of_isBlack r⟩).2))
  · rw[dif_neg t,dif_neg r] at y;exact congrArg Subtype.val (σ.injective (Subtype.ext y))
 refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨o,by simp⟩),fun p q a=>by
  simp only[Equiv.ofBijective_apply];rw[w p,w q];dsimp[s];have B:=gridAdj_opposite_color a;by_cases t:isBlack p=true
  · have r:isBlack q=false:=by cases e:isBlack q<;>simp_all
    rw[dif_pos t,dif_neg (show ¬isBlack q=true by simp[r])];exact hcop ⟨p,mem_U_set_of_isBlack t⟩ ⟨q,mem_V_set_of_isBlack_false r⟩ a
  · have A:isBlack p=false:=Bool.eq_false_iff.mpr t;have r:isBlack q=true:=by cases e:isBlack q<;>simp_all
    rw[dif_neg t,dif_pos r];exact (hcop ⟨q,mem_U_set_of_isBlack r⟩ ⟨p,mem_V_set_of_isBlack_false A⟩ (gridAdj_symm a)).symm⟩
lemma grid_labeling_of_hall (m n:ℕ) (σ:V_set m n ≃ evenLabels (m*n)) (hhall:∀T:Finset (oddLabels (m*n)),T.card<=((U_set m n).filter fun u=>∃y∈T,∀v:V_set m n,gridAdj m n u v.1->Coprime y.1 (σ v).1).card):∃f:Fin m×Fin n ≃ Fin (m*n),∀p q:Fin m×Fin n,gridAdj m n p q->Coprime ((f p:ℕ)+1) ((f q:ℕ)+1):=by
 let t:oddLabels (m*n)->Finset (U_set m n):=fun y=>univ.filter fun u:U_set m n=>∀v:V_set m n,gridAdj m n u.1 v.1->Coprime y.1 (σ v).1
 have g:∀T:Finset (oddLabels (m*n)),T.card<=(T.biUnion t).card:=fun T=>(hhall T).trans_eq (card_bij (fun u _=>u.1) (fun u j=>by simp only[ab,l,O,true_and,t] at j;rcases j with ⟨y,i,w⟩;exact l.mpr ⟨u.2,y,i,w⟩) (fun _ _ _ _ h=>Subtype.ext h) (fun u j=>by simp only[l] at j;rcases j with ⟨B,y,i,w⟩;exact ⟨⟨u,B⟩,ab.mpr ⟨y,i,l.mpr ⟨O _,w⟩⟩,rfl⟩)).symm
 obtain ⟨b,o,r⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp g
 let s:=Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨o,by simp only[Fintype.card_coe,card_oddLabels,card_U_set]⟩)
 exact grid_labeling_of_bipartite_match m n σ s.symm fun u v a=>by have j:=(l.mp (r (s.symm u))).2;have c:b (s.symm u)=u:=s.apply_symm_apply u;rw[c] at j;exact j v a
def gridNeighbors (m n:ℕ) (u:Fin m×Fin n):Finset (Fin m×Fin n):=(V_set m n).filter (gridAdj m n u)
lemma mem_gridNeighbors {m n:ℕ} {u v:Fin m×Fin n} (hu:u∈U_set m n):v∈gridNeighbors m n u<->gridAdj m n u v:=by
 simp only[gridNeighbors,l,and_iff_right_iff_imp];intro t;have w:=gridAdj_opposite_color t;have y:isBlack u=true:=(l.mp hu).2;refine l.mpr ⟨O v,?_⟩;cases h:isBlack v
 · rfl
 · exact False.elim (w (y.trans h.symm))
private lemma nb4 {m n:ℕ} (u:Fin m×Fin n):(univ.filter fun p:Fin m×Fin n=>gridAdj m n u p).card<=4:=by
 let f:Fin 4->Fin m×Fin n
  | 0=>(⟨min (u.1.val+1) (m-1),by omega⟩,u.2)
  | 1=>(⟨u.1.val-1,by omega⟩,u.2)
  | 2=>(u.1,⟨min (u.2.val+1) (n-1),by omega⟩)
  | 3=>(u.1,⟨u.2.val-1,by omega⟩)
 have t:univ.filter (fun p:Fin m×Fin n=>gridAdj m n u p)⊆univ.image f:=by
  intro v o;have s:=(l.mp o).2;simp only[aH,O,true_and];rcases s with ⟨r,j|j⟩|⟨r,j|j⟩
  · refine ⟨2,Prod.ext r ?_⟩;dsimp[f];exact Fin.ext (by dsimp;omega)
  · refine ⟨3,Prod.ext r ?_⟩;dsimp[f];exact Fin.ext (by dsimp;omega)
  · refine ⟨0,Prod.ext ?_ r⟩;dsimp[f];exact Fin.ext (by dsimp;omega)
  · refine ⟨1,Prod.ext ?_ r⟩;dsimp[f];exact Fin.ext (by dsimp;omega)
 exact (C t).trans (card_image_le.trans (by simp))
lemma card_gridNeighbors_le_four {m n:ℕ} (u:Fin m×Fin n):(gridNeighbors m n u).card<=4:=(C (fun v o=>l.mpr ⟨O v,(l.mp o).2⟩)).trans (nb4 u)
lemma card_whiteNeighbors_le_four {m n:ℕ} (v:Fin m×Fin n):((U_set m n).filter fun u=>gridAdj m n u v).card<=4:=(C (fun u r=>l.mpr ⟨O u,gridAdj_symm (l.mp r).2⟩)).trans (nb4 v)
lemma gridNeighbors_nonempty {m n:ℕ} (_hm:2<=m) (hn:2<=n) {u:Fin m×Fin n} (hu:u∈U_set m n):(gridNeighbors m n u).Nonempty:=by
 by_cases hj:u.2.val+1<n
 · exact ⟨(u.1,⟨u.2.val+1,hj⟩),(mem_gridNeighbors hu).mpr (.inl ⟨rfl,.inl rfl⟩)⟩
 · exact ⟨(u.1,⟨u.2.val-1,by omega⟩),(mem_gridNeighbors hu).mpr (.inl ⟨rfl,.inr (by dsimp;omega)⟩)⟩
lemma two_hop_card_le_sixteen {m n:ℕ} {u₁:Fin m×Fin n} (_hu₁:u₁∈U_set m n):((U_set m n).filter fun u₂=>¬Disjoint (gridNeighbors m n u₁) (gridNeighbors m n u₂)).card<=16:=by
 have u:(U_set m n).filter (fun u₂=>¬Disjoint (gridNeighbors m n u₁) (gridNeighbors m n u₂))⊆(gridNeighbors m n u₁).biUnion fun v=>(U_set m n).filter fun u₂=>gridAdj m n u₂ v:=by
  intro u₂ w;simp only[l,Finset.not_disjoint_iff,ab] at w ⊢;rcases w with ⟨y,v,s,t⟩;exact ⟨v,s,y,(mem_gridNeighbors y).mp t⟩
 refine (C u).trans (card_biUnion_le.trans ?_)
 exact (sum_le_sum fun v _=>card_whiteNeighbors_le_four v).trans (by simp;exact Nat.mul_le_mul_right 4 (card_gridNeighbors_le_four u₁))
end
end Sh

namespace Tier3
open OMA.S_grid_prime_labeling Sh
section
open Finset hiding mem_cons prod_cons
open Nat (Coprime card_Icc cast_add cast_mul cast_nonneg cast_one cast_pos cast_sub cast_sum cast_zero chineseRemainder div_add_mod div_eq_of_lt div_le_div_right le_of_dvd le_sqrt mem_primesLE mod_eq_of_lt mod_lt mod_two_eq_zero_or_one mul_add_div mul_add_mod mul_le_mul_left mul_le_mul_right ne_of_lt prime_dvd_prime_iff_eq prime_two primesLE primesLE_card_eq_primeCounting sqrt_le sqrt_pos succ_mul)
open Real (exp exp_le_exp exp_nat_mul exp_one_lt_d9 le_sqrt_of_sq_le log log_le_log log_pos log_pow log_two_gt_d9 log_two_lt_d9 mul_self_sqrt sqrt_le_sqrt sqrt_pos sqrt_sq)
open List (mem_cons mem_cons_self mem_cons_of_mem mem_toFinset pairwise_cons mem_append mem_append_left prod_cons take_succ_cons toFinset_card_le nodup_cons)
lemma dr {a b c:R} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
lemma dl {a b c:R} (ha:0<=a) (hb:0<b) (h:b<=c):a/c<=a/b:=div_le_div_of_nonneg_left ha hb h
lemma cl {a b:ℕ} (h:a<=b):(a:R)<=b:=Nat.cast_le.mpr h
lemma cp {a:ℕ} (h:0<a):(0:R)<a:=Nat.cast_pos.mpr h
lemma mc0 {α:Type*} {a:α} {l:List α}:a∈a::l:=List.mem_cons_self
lemma mcm {α:Type*} {a:α} (b:α) {l:List α} (h:a∈l):a∈b::l:=List.mem_cons_of_mem b h
lemma pwc {α:Type*} {r:α->α->Prop} {a:α} {l:List α}:(a::l).Pairwise r<->(∀ b∈l,r a b)/\l.Pairwise r:=List.pairwise_cons
lemma isr {α:Type*} [DecidableEq α] {s t:Finset α}:s∩t⊆t:=Finset.inter_subset_right
lemma csd {α:Type*} [DecidableEq α] {s t:Finset α} (h:s⊆t):(t \ s).card=t.card - s.card:=Finset.card_sdiff_of_subset h
lemma mtf {α:Type*} [DecidableEq α] {a:α} {l:List α}:a∈l.toFinset<->a∈l:=List.mem_toFinset
lemma dmz {a b:ℕ} (h:b%a=0):a∣b:=Nat.dvd_of_mod_eq_zero h
lemma dml (a b:ℕ):a/b*b<=a:=Nat.div_mul_le_self a b
lemma cn (a:ℕ):(0:R)<=a:=Nat.cast_nonneg a
lemma nz {a:ℕ} (h:0<a):(a:R)≠0:=(Nat.cast_pos.mpr h).ne'
noncomputable abbrev sr:=Real.sqrt
abbrev GP (m n:ℕ):=Fin m × Fin n
abbrev eL:=evenLabels
abbrev oL:=oddLabels
abbrev pL:=primesLE
abbrev mem_oddLabels:=@Sh.mem_oddLabels_iff
private abbrev mem_evenLabels:=@Sh.mem_evenLabels_iff
abbrev gridAdj_isBlack_ne:=@Sh.gridAdj_opposite_color
def colIdx {m n:ℕ} (p:Fin m × Fin n):ℕ:=p.2.val*m+p.1.val
lemma colIdx_lt {m n:ℕ} (p:Fin m × Fin n):colIdx p < m*n:=by
 have h1:=p.1.isLt;have h2:=p.2.isLt;dsimp[colIdx];nlinarith
lemma Jz {m n:ℕ}:Function.Injective (@colIdx m n):=by
 intro p q h;dsimp[colIdx] at h;have h1:=p.1.isLt;have h2:=q.1.isLt;have hm:0 < m:=Nat.lt_of_le_of_lt (Nat.zero_le _) h1;have hq:=congrArg (·/m) h;have hr:=congrArg (· % m) h;rw[mul_comm p.2.val,mul_comm q.2.val,mul_add_div hm,mul_add_div hm,div_eq_of_lt h1,div_eq_of_lt h2] at hq;rw[mul_comm p.2.val,mul_comm q.2.val,mul_add_mod,mul_add_mod,mod_eq_of_lt h1,mod_eq_of_lt h2] at hr;ext <;> omega
def Qr (m n k:ℕ) (hk:k < m*n):GP m n:=
 have hm:0 < m:=Nat.pos_of_ne_zero fun h=>by simp[h] at hk
 (⟨k % m,mod_lt k hm⟩,⟨k/m,(Nat.div_lt_iff_lt_mul hm).mpr (by rw[mul_comm];exact hk)⟩)
lemma G3 {m n k:ℕ} (hk:k < m*n):colIdx (Qr m n k hk)=k:=by
 dsimp[colIdx,Qr];rw[mul_comm,div_add_mod]
lemma Gb (t:ℕ):(-1:ℤ) ^ t=if t % 2=0 then 1 else -1:=by
 rcases mod_two_eq_zero_or_one t with h | h
 . obtain ⟨r,rfl⟩:=dmz h;simp[pow_mul]
 . have:t=2*(t/2)+1:=by omega
   rw[if_neg (by omega),this,pow_add,pow_mul];norm_num
lemma _z (t:ℕ):∑ i∈range t,(-1:ℤ) ^ i=if t % 2=0 then 0 else 1:=by
 induction t with
 | zero=>simp
 | succ t ih=>rw[sum_range_succ,ih,Gb];rcases mod_two_eq_zero_or_one t with h | h <;> simp[h,show (t+1) % 2=1 - t % 2 by omega]
def K0 (m n k:ℕ):Finset (GP m n):=(U_set m n).filter (fun p=>colIdx p < k)
def V_lt (m n k:ℕ):Finset (Fin m × Fin n):=(V_set m n).filter (fun p=>colIdx p < k)
lemma Kp (m n k:ℕ):K0 m n k∪V_lt m n k=univ.filter (fun p:GP m n=>colIdx p < k):=by
 ext p;simp only[K0,V_lt,U_set,V_set,mem_union,l,O,true_and];cases isBlack p <;> simp
lemma Kw (m n k:ℕ):Disjoint (K0 m n k) (V_lt m n k):=
 X.mpr fun p h1 h2=>by have a1:=(l.mp (l.mp h1).1).2;have a2:=(l.mp (l.mp h2).1).2;rw[a1] at a2;contradiction
lemma Gm {m n k:ℕ} (hk:k<=m*n):(K0 m n k).card+(V_lt m n k).card=k:=by
 rw[← card_union_of_disjoint (Kw m n k),Kp]
 refine (card_bij (fun p _=>colIdx p) (fun p hp=>ae.mpr (l.mp hp).2) (fun _ _ _ _ h=>Jz h)
  fun x hx=>⟨Qr m n x ((ae.mp hx).trans_le hk),l.mpr ⟨O _,by rw[G3];exact ae.mp hx⟩,G3 _⟩).trans (card_range k)
lemma Gn {m n k:ℕ} (hm:0 < m) (hk:k<=m*n):((K0 m n k).card:ℤ) - (V_lt m n k).card=(if m % 2=0 then 0 else if (k/m) % 2=0 then 0 else 1)+(-1:ℤ) ^ (k/m)*(if (k % m) % 2=0 then 0 else 1):=by
 have hs1:∑ p∈K0 m n k,(if isBlack p then (1:ℤ) else -1)=(K0 m n k).card:=(by rw[a0 rfl (g:=fun _=>(1:ℤ)) fun p hp=>by simp[(l.mp (l.mp hp).1).2]];simp);have hs2:∑ p∈V_lt m n k,(if isBlack p then (1:ℤ) else -1)= -((V_lt m n k).card:ℤ):=by rw[a0 rfl (g:=fun _=>(-1:ℤ)) fun p hp=>by simp[(l.mp (l.mp hp).1).2]];simp
 have a6:((K0 m n k).card:ℤ) - (V_lt m n k).card=∑ x∈range k,(-1:ℤ) ^ (x % m+x/m):=by
  calc ((K0 m n k).card:ℤ) - (V_lt m n k).card =
   ∑ p∈univ.filter (fun p:GP m n=>colIdx p < k),if isBlack p then (1:ℤ) else -1:=by rw[← Kp,sum_union (Kw m n k),hs1,hs2];ring
   _=∑ x∈range k,(-1:ℤ) ^ (x % m+x/m):=
    sum_bij (fun p _=>colIdx p) (fun p hp=>ae.mpr (l.mp hp).2) (fun _ _ _ _ h=>Jz h)
     (fun x hx=>⟨Qr m n x ((ae.mp hx).trans_le hk),l.mpr ⟨O _,by rw[G3];exact ae.mp hx⟩,G3 _⟩)
     fun p _=>by have hi:colIdx p % m+colIdx p/m=p.1.val+p.2.val:=(by dsimp[colIdx];rw[mul_comm p.2.val,mul_add_mod,mod_eq_of_lt p.1.isLt,mul_add_div hm,div_eq_of_lt p.1.isLt];omega);rw[hi,Gb];dsimp[isBlack];rcases mod_two_eq_zero_or_one (p.1.val+p.2.val) with h2 | h2 <;> simp[h2]
 have a4:∀ q i,i < m->(q*m+i) % m=i/\(q*m+i)/m=q:=fun q i hi=>by rw[mul_comm q m,mul_add_mod,mod_eq_of_lt hi,mul_add_div hm,div_eq_of_lt hi,add_zero];exact ⟨rfl,rfl⟩
 let q:=k/m;let r:=k % m
 have a5:∑ x∈range (q*m),(-1:ℤ) ^ (x % m+x/m)=∑ j∈range q,(-1:ℤ) ^ j*∑ i∈range m,(-1:ℤ) ^ i:=by
  induction q with
  | zero=>simp
  | succ q' ih =>
   rw[succ_mul,sum_range_add,ih,sum_range_succ,mul_sum];congr 1;refine a0 rfl fun i hi=>by rcases a4 q' i (ae.mp hi) with ⟨h1,h2⟩;rw[h1,h2,pow_add,mul_comm]
 have a3:∑ i∈range r,(-1:ℤ) ^ ((q*m+i) % m+(q*m+i)/m)=(-1:ℤ) ^ q*∑ i∈range r,(-1:ℤ) ^ i:=by
  rw[mul_sum];refine a0 rfl fun i hi=>by rcases a4 q i ((ae.mp hi).trans (mod_lt k hm)) with ⟨h1,h2⟩;rw[h1,h2,pow_add,mul_comm]
 rw[a6,show k=q*m+r from (by rw[mul_comm];exact (div_add_mod k m).symm),sum_range_add,a5,a3,
  _z m,_z r]
 have a8:=a4 q r (mod_lt k hm);rw[a8.2,a8.1];by_cases hm2:m % 2=0 <;> simp[hm2,_z q]
lemma Gp {m n k:ℕ} (hm:0 < m) (hk:k<=m*n):|((K0 m n k).card:ℤ) - (V_lt m n k).card|<=1:=by
 rw[Gn hm hk,Gb];split_ifs <;> norm_num
def U_slice (m n a b:ℕ):Finset (Fin m × Fin n):=(U_set m n).filter (fun p=>a ≤ colIdx p ∧ colIdx p < b)
def V_slice (m n a b:ℕ):Finset (Fin m × Fin n):=(V_set m n).filter (fun p=>a ≤ colIdx p ∧ colIdx p < b)
lemma J0 {m n a b:ℕ}:U_slice m n a b=K0 m n b \ K0 m n a:=by
 ext p;simp only[U_slice,K0,mem_filter,mem_sdiff];constructor;· rintro ⟨h1,_,_⟩;exact ⟨⟨h1,by omega⟩,fun h=>by omega⟩
 . rintro ⟨⟨h1,_⟩,h3⟩;exact ⟨h1,by by_contra;exact h3 ⟨h1,by omega⟩,by omega⟩
lemma V_slice_eq_sdiff {m n a b:ℕ}:V_slice m n a b=V_lt m n b \ V_lt m n a:=by
 ext p;simp only[V_slice,V_lt,mem_filter,mem_sdiff];constructor;· rintro ⟨h1,_,_⟩;exact ⟨⟨h1,by omega⟩,fun h=>by omega⟩
 . rintro ⟨⟨h1,_⟩,h3⟩;exact ⟨h1,by by_contra;exact h3 ⟨h1,by omega⟩,by omega⟩
lemma Jr {m n a b:ℕ} (hab:a<=b):K0 m n a⊆K0 m n b:=fun _ h =>
 l.mpr ⟨(l.mp h).1,(l.mp h).2.trans_le hab⟩
lemma V_lt_mono {m n a b:ℕ} (hab:a ≤ b):V_lt m n a⊆V_lt m n b:=fun _ h =>
 l.mpr ⟨(l.mp h).1,(l.mp h).2.trans_le hab⟩
lemma _7 {m n a b:ℕ} (hab:a<=b) (hb:b<=m*n):(U_slice m n a b).card+(V_slice m n a b).card=b - a:=by
 rw[J0,V_slice_eq_sdiff,csd (Jr hab),csd (V_lt_mono hab)];have:=Gm (m:=m) (n:=n) (hab.trans hb);have:=Gm (m:=m) (n:=n) hb;have:=C (Jr (m:=m) (n:=n) hab);have:=C (V_lt_mono (m:=m) (n:=n) hab);omega
lemma card_U_slice_sub_V_slice {m n a b:ℕ} (hm:0 < m) (hab:a ≤ b) (hb:b ≤ m*n):|((U_slice m n a b).card:ℤ) - (V_slice m n a b).card| ≤ 2:=by
 rw[J0,V_slice_eq_sdiff,csd (Jr hab),csd (V_lt_mono hab),
  cast_sub (C (Jr hab)),cast_sub (C (V_lt_mono hab))]
 have:=abs_le.mp (Gp (m:=m) (n:=n) hm (hab.trans hb));have:=abs_le.mp (Gp (m:=m) (n:=n) hm hb);rw[abs_le];constructor <;> omega
lemma card_U_slice_le_half_add {m n a b:ℕ} (hm:0 < m) (hab:a ≤ b) (hb:b ≤ m*n):(U_slice m n a b).card ≤ (b - a)/2+1:=by
 have:=_7 hab hb;have:=abs_le.mp (card_U_slice_sub_V_slice hm hab hb);omega
lemma card_V_slice_le_half_add {m n a b:ℕ} (hm:0 < m) (hab:a ≤ b) (hb:b ≤ m*n):(V_slice m n a b).card ≤ (b - a)/2+1:=by
 have:=_7 hab hb;have:=abs_le.mp (card_U_slice_sub_V_slice hm hab hb);omega
lemma gridAdj_colIdx_diff_le {m n:ℕ} {p q:Fin m × Fin n} (h:gridAdj m n p q):colIdx p ≤ colIdx q+m ∧ colIdx q ≤ colIdx p+m:=by
 dsimp[colIdx];rcases h with ⟨hi,hj | hj⟩ | ⟨hj,_⟩
 . rw[congrArg Fin.val hi,← hj,succ_mul];omega
 . rw[congrArg Fin.val hi,← hj,succ_mul];omega
 . rw[congrArg Fin.val hj];omega
open Classical in
noncomputable def gridNbr3 (m n:ℕ) (u:Fin m × Fin n):Finset (Fin m × Fin n):=univ.filter (gridAdj m n u)
noncomputable abbrev gN:=gridNbr3
lemma mem_gridNbr3 {m n:ℕ} {u v:Fin m × Fin n}:v∈gridNbr3 m n u ↔ gridAdj m n u v:=by simp[gridNbr3]
def Qs {m n:ℕ} (u v:GP m n):Fin 4:=
 if u.1.val=v.1.val then (if u.2.val < v.2.val then 0 else 1) else (if u.1.val < v.1.val then 2 else 3)
lemma Kx {m n:ℕ} (u:GP m n):Set.InjOn (Qs u) (gN m n u):=by
 intro v1 h1 v2 h2 heq;have a1:=mem_gridNbr3.mp h1;have a2:=mem_gridNbr3.mp h2;dsimp[Qs] at heq;rcases a1 with ⟨i1,j1 | j1⟩ | ⟨j1,i1 | i1⟩ <;> rcases a2 with ⟨i2,j2 | j2⟩ | ⟨j2,i2 | i2⟩
 all_goals
  try have:= congrArg Fin.val i1
  try have:= congrArg Fin.val j1
  try have:= congrArg Fin.val i2
  try have:= congrArg Fin.val j2
  split_ifs at heq <;> first | (ext <;> omega)
lemma card_gridNeighbors_le (m n:ℕ) (u:Fin m × Fin n):(gridNbr3 m n u).card ≤ 4:=
 (card_le_card_of_injOn (Qs u) (fun _ _=>O _) (Kx u)).trans_eq (by simp)
lemma nbrs_cross_le_two {m n:ℕ} (u:Fin m × Fin n) (c:ℕ):(colIdx u < c → ((gridNbr3 m n u).filter (fun v=>c ≤ colIdx v)).card ≤ 2) ∧ (c ≤ colIdx u → ((gridNbr3 m n u).filter (fun v=>colIdx v < c)).card ≤ 2):=by
 have hd:∀ v∈gN m n u,
  (colIdx u < colIdx v->Qs u v∈({0,2}:Finset (Fin 4))) /\
  (colIdx v < colIdx u->Qs u v∈({1,3}:Finset (Fin 4))):=by
  intro v hv;have a:=mem_gridNbr3.mp hv;dsimp[Qs,colIdx] at *
  rcases a with ⟨hi,hj | hj⟩ | ⟨hj,hi | hi⟩ <;> [have:=congrArg Fin.val hi;have:=congrArg Fin.val hi;have:=congrArg Fin.val hj;have:=congrArg Fin.val hj]
  . rw[if_pos (by omega),if_pos (by omega)];simp;nlinarith
  . rw[if_pos (by omega),if_neg (by omega)];simp;nlinarith
  . rw[if_neg (by omega),if_pos (by omega)];simp;rw[this];omega
  . rw[if_neg (by omega),if_neg (by omega)];simp;rw[this];omega
 constructor <;> intro hc
 . refine (card_le_card_of_injOn (Qs u) (t:=({0,2}:Finset (Fin 4)))
    (fun v hv=>mem_coe.mpr ((hd v (l.mp hv).1).1 (hc.trans_le (l.mp hv).2))) ((Kx u).mono (filter_subset _ _))).trans (by decide)
 . refine (card_le_card_of_injOn (Qs u) (t:=({1,3}:Finset (Fin 4)))
    (fun v hv=>mem_coe.mpr ((hd v (l.mp hv).1).2 ((l.mp hv).2.trans_le hc))) ((Kx u).mono (filter_subset _ _))).trans (by decide)
open Classical in
noncomputable def nbrSet {m n:ℕ} (σ:V_set m n ≃ evenLabels (m*n)) (T:Finset ℕ):Finset (Fin m × Fin n):=
 (U_set m n).filter fun u=>∃ y∈T,∀ v,(hv:v∈V_set m n) → gridAdj m n u v → Coprime y (σ ⟨v,hv⟩).val
open Classical in
lemma grid_labeling_of_hall {m n:ℕ} (σ:V_set m n ≃ evenLabels (m*n)) (hHall:∀ T⊆oddLabels (m*n),T.card ≤ (nbrSet σ T).card):∃ f:Fin m × Fin n ≃ Fin (m*n),∀ p q:Fin m × Fin n,gridAdj m n p q → Coprime ((f p:ℕ)+1) ((f q:ℕ)+1):=by
 refine Sh.grid_labeling_of_hall m n σ fun T=>?_;have hc:=(hHall _ (Finset.image_subset_iff.mpr fun y _=>y.2)).trans_eq' (card_image_of_injective T Subtype.val_injective);refine hc.trans_eq (congrArg Finset.card ?_);ext u;simp only[nbrSet,l,aH,Subtype.exists]
 exact ⟨fun ⟨h,_,⟨a,ha,ht,rfl⟩,hc⟩=>⟨h,a,ha,ht,fun v=>hc v.1 v.2⟩,
  fun ⟨h,a,ha,ht,hc⟩=>⟨h,a,⟨a,ha,ht,rfl⟩,fun v hv=>hc ⟨v,hv⟩⟩⟩
lemma exists_smallest_k_le {E:Finset ℕ} (w:ℕ → ℝ) (k:ℕ) (hk:k ≤ E.card):∃ R⊆E,R.card=k ∧ ∀ r∈R,∀ e∈E \ R,w r ≤ w e:=by
 induction k with
 | zero=>exact ⟨∅,Finset.empty_subset _,rfl,fun _ h=>by simp at h⟩
 | succ k ih =>
  obtain ⟨R,hRE,hRc,hRo⟩:=ih (Nat.le_of_succ_le hk);obtain ⟨x,hx,hxmin⟩:=Finset.exists_min_image (E \ R) w (by rw[← card_pos,csd hRE];omega)
  refine ⟨insert x R,Finset.insert_subset_iff.mpr ⟨(a7.mp hx).1,hRE⟩,
   by rw[card_insert_of_notMem (a7.mp hx).2,hRc],fun r hr e he=>?_⟩
  have a3:e∈E \ R:=a7.mpr ⟨(a7.mp he).1,fun h=>(a7.mp he).2 (mem_insert_of_mem h)⟩;rcases mem_insert.mp hr with rfl | hrR;exact hxmin e a3;exact hRo r hrR e a3
lemma sum_smallest_k_le {E R:Finset ℕ} (hRE:R⊆E) (w:ℕ → ℝ) (hord:∀ r∈R,∀ e∈E \ R,w r ≤ w e) (g:ℝ → ℝ) (hg:Monotone g):(E.card:ℝ)*∑ r∈R,g (w r) ≤ (R.card:ℝ)*∑ e∈E,g (w e):=by
 have hp:∑ e∈E,g (w e)=(∑ r∈R,g (w r))+∑ e∈E \ R,g (w e):=(by rw[← Finset.sum_sdiff hRE,add_comm]);have hc:(E.card:ℝ)=(R.card:ℝ)+((E \ R).card:ℝ):=by have:=csd hRE;have:=C hRE;exact_mod_cast (by omega:E.card=R.card+(E \ R).card)
 have hcr:((E \ R).card:ℝ)*∑ r∈R,g (w r)<=(R.card:ℝ)*∑ e∈E \ R,g (w e):=by
  rw[mul_sum,show (R.card:ℝ)*∑ e∈E \ R,g (w e)=∑ _r∈R,∑ e∈E \ R,g (w e) by simp];exact sum_le_sum fun r hr=>by simpa using sum_le_sum fun e he=>hg (hord r hr e he)
 rw[hp,hc];linarith
abbrev Mask4:=Bool × Bool
abbrev M4:=Mask4
def maskOf4 (x:ℕ):Mask4:=(x % 3 == 0,x % 5 == 0)
def c4 (M:Mask4):ℕ:=(if M.1 then 1 else 2)*(if M.2 then 1 else 4)
def g4 (M:M4):ℕ:=(if M.1 then 3 else 1)*(if M.2 then 5 else 1)
lemma c4_pos (M:Mask4):0 < c4 M:=by rcases M with ⟨a,b⟩;cases a <;> cases b <;> decide
lemma c4_le_8 (M:Mask4):c4 M ≤ 8:=by rcases M with ⟨a,b⟩;cases a <;> cases b <;> decide
lemma W3 (M:M4):g4 M∣15:=by rcases M with ⟨a,b⟩;cases a <;> cases b <;> decide
def compatible4 (A D:Mask4):Bool:=!(A.1 && D.1) && !(A.2 && D.2)
abbrev cm:=compatible4
lemma J6 (D:M4):cm (false,false) D=true:=by rcases D with ⟨a,b⟩;cases a <;> cases b <;> rfl
lemma Jw {x y:ℕ} (h:x % 30=y % 30):maskOf4 x=maskOf4 y:=by simp[maskOf4,show x % 3=y % 3 by omega,show x % 5=y % 5 by omega]
def J1 (isOdd:Bool) (M:M4):Finset ℕ:=(range 30).filter fun r=>(r % 2 == (if isOdd then 1 else 0)) && (maskOf4 r == M)
lemma Je (isOdd:Bool) (M:M4):(J1 isOdd M).card=c4 M:=by cases isOdd <;> rcases M with ⟨a,b⟩ <;> cases a <;> cases b <;> decide
def parityClass4 (N:ℕ) (isOdd:Bool) (M:Mask4):Finset ℕ:=(Icc 1 N).filter fun x=>(x % 2 == (if isOdd then 1 else 0)) && (maskOf4 x == M)
abbrev pc4:=parityClass4
lemma Q8 (N q r:ℕ) (hq:0 < q) (hr:r < q):
 |(((Icc 1 N).filter (fun x=>x % q=r)).card:ℝ) - (N:ℝ)/(q:ℝ)|<=1:=by
 let S:=(Icc 1 N).filter fun x=>x % q=r
 have hhi:S.card<=N/q+1:=by
  refine (card_le_card_of_injOn (·/q) (fun x hx=>ae.mpr (Nat.lt_succ_of_le (div_le_div_right (ag.mp (l.mp hx).1).2)))
   fun x hx y hy h=>by dsimp only at h;rw[← div_add_mod x q,← div_add_mod y q,h,(l.mp hx).2,(l.mp hy).2]).trans_eq (card_range _)
 have hlo:N/q<=S.card:=by
  let f:ℕ->ℕ:=fun k=>if r=0 then (k+1)*q else k*q+r;refine (card_range (N/q)).symm.trans_le (card_le_card_of_injOn f (fun k hk=>?_) fun k1 _ k2 _ h=>?_)
  . have hk':=ae.mp hk;have hm:(k+1)*q<=N:=(mul_le_mul_right q hk').trans (dml N q);dsimp[f];split_ifs with hr0
    . exact l.mpr ⟨ag.mpr ⟨by nlinarith,hm⟩,by rw[Nat.mul_mod_left,hr0]⟩
    . exact l.mpr ⟨ag.mpr ⟨by omega,by nlinarith⟩,by rw[Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,mod_eq_of_lt hr]⟩
  . dsimp[f] at h;split_ifs at h <;> nlinarith
 have: (N:R)/q - 1 < ((N/q:ℕ):R):=by rw[sub_lt_iff_lt_add,div_lt_iff₀ (by exact_mod_cast hq)];exact_mod_cast (show N < (N/q+1)*q by have:=div_add_mod N q;have:=mod_lt N hq;nlinarith)
 have: ((N/q:ℕ):R)<=(N:R)/q:=(le_div_iff₀ (by exact_mod_cast hq)).mpr (by exact_mod_cast dml N q);rw[abs_le];constructor <;> linarith [show ((N/q:ℕ):R)<=S.card by exact_mod_cast hlo,show (S.card:R)<=((N/q:ℕ):R)+1 by exact_mod_cast hhi]
lemma crt_div_class_card4 (N d:ℕ) (hd:0 < d) (hd30:Coprime d 30) (isOdd:Bool) (M:Mask4):|(((parityClass4 N isOdd M).filter (fun x=>d∣x)).card:ℝ) - (c4 M:ℝ)/30*(N:ℝ)/(d:ℝ)| ≤ (c4 M:ℝ):=by
 have a3:Coprime 30 d:=hd30.symm;let b:ℕ->ℕ:=fun r=>(chineseRemainder a3 r 0).1;have a5:∀ r,b r < 30*d:=fun r=>Nat.chineseRemainder_lt_mul a3 r 0 (by norm_num) hd.ne';have a4:∀ r,b r ≡ r [MOD 30]:=fun r=>(chineseRemainder a3 r 0).2.1;have hbd:∀ r,b r ≡ 0 [MOD d]:=fun r=>(chineseRemainder a3 r 0).2.2
 have hpart:(pc4 N isOdd M).filter (fun x=>d∣x) =
  (J1 isOdd M).biUnion fun r=>(Icc 1 N).filter fun x=>x % (30*d)=b r:=by
  ext x;simp only[ab,l,pc4,parityClass4,ag,J1,ae,Bool.and_eq_true,beq_iff_eq];constructor
  . rintro ⟨⟨hI,hp⟩,hxd⟩;have h1:=(Nat.mod_modEq x 30).symm.trans (a4 (x % 30)).symm;have h2:=(Nat.modEq_zero_iff_dvd.mpr hxd).trans (hbd (x % 30)).symm;have h3:=(Nat.modEq_and_modEq_iff_modEq_mul a3).mp ⟨h1,h2⟩;change x % (30*d)=b (x % 30) % (30*d) at h3;rw[mod_eq_of_lt (a5 _)] at h3;exact ⟨x % 30,⟨mod_lt x (by decide),by omega,(Jw (Nat.mod_mod x 30)).trans hp.2⟩,hI,h3⟩
  . rintro ⟨r,⟨hr,hp⟩,hI,hxm⟩;have a6:x ≡ b r [MOD 30*d]:=(by change x % (30*d)=b r % (30*d);rw[hxm,mod_eq_of_lt (a5 r)]);have h30:x % 30=r:=by have:=(a6.of_dvd (dvd_mul_right 30 d)).trans (a4 r);change x % 30=r % 30 at this;rwa[mod_eq_of_lt hr] at this
    exact ⟨⟨hI,by omega,(Jw (by rw[h30,mod_eq_of_lt hr])).trans hp.2⟩,
     Nat.modEq_zero_iff_dvd.mp ((a6.of_dvd (dvd_mul_left d 30)).trans (hbd r))⟩
 rw[hpart,card_biUnion]
 . push_cast
   have hsum:(∑ r∈J1 isOdd M,(((Icc 1 N).filter (fun x=>x % (30*d)=b r)).card:R)) - (c4 M:R)/30*N/d =
    ∑ r∈J1 isOdd M,((((Icc 1 N).filter (fun x=>x % (30*d)=b r)).card:R) - N/((30*d:ℕ):R)):=by
    rw[sum_sub_distrib,am,Je,nsmul_eq_mul];push_cast;ring
   rw[hsum];refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (sum_le_sum fun r _=>Q8 N (30*d) (b r) (by omega) (a5 r)).trans_eq (by rw[am,Je,nsmul_eq_mul,mul_one])
 . intro r1 h1 r2 h2 a9;refine X.mpr fun x hx1 a8=>a9 ?_;have hm:r1 ≡ r2 [MOD 30]:=(a4 r1).symm.trans (by rw[← (l.mp hx1).2,(l.mp a8).2];exact a4 r2);change r1 % 30=r2 % 30 at hm;rwa[mod_eq_of_lt (ae.mp (l.mp h1).1),mod_eq_of_lt (ae.mp (l.mp h2).1)] at hm
lemma Ks (N k:ℕ) (hk:0 < k):((Icc 1 N).filter (fun x=>k∣x)).card<=N/k:=by
 rw[← show (Icc 1 (N/k)).card=N/k by simp[card_Icc]];refine card_le_card_of_injOn (·/k) (fun x hx=>?_) (fun x hx y hy h=>?_)
 . obtain ⟨q,rfl⟩:=(l.mp hx).2;have hI:=ag.mp (l.mp hx).1;dsimp only;rw[mem_coe,mem_Icc,Nat.mul_div_cancel_left q hk];exact ⟨Nat.pos_of_ne_zero fun h0=>by simp[h0] at hI,(Nat.le_div_iff_mul_le hk).mpr (by rw[mul_comm];exact hI.2)⟩
 . obtain ⟨qx,rfl⟩:=(l.mp hx).2;obtain ⟨qy,rfl⟩:=(l.mp hy).2;dsimp only at h;rw[Nat.mul_div_cancel_left qx hk,Nat.mul_div_cancel_left qy hk] at h;rw[h]
lemma Gc (N d:ℕ) (hd:0 < d) (a4:Coprime d 30) (isOdd:Bool) (M:M4):((pc4 N isOdd M).filter (fun x=>d∣x)).card<=N/((if isOdd then 1 else 2)*g4 M*d):=by
 let g:=(if isOdd then 1 else 2)*g4 M;have a3:g∣30:=by cases isOdd <;> rcases M with ⟨a,b⟩ <;> cases a <;> cases b <;> decide
 have a8:0 < g:=Nat.pos_of_ne_zero fun h0=>by rw[h0] at a3;exact absurd a3 (by decide)
 refine (C fun x hx=>?_).trans (Ks N (g*d) (Nat.mul_pos a8 hd));rcases l.mp hx with ⟨a5,a9⟩;rcases l.mp a5 with ⟨a6,hp⟩;simp only[Bool.and_eq_true,beq_iff_eq] at hp;have hm1:(if isOdd then 1 else 2)∣x:=by cases isOdd;exact dmz hp.1;exact one_dvd x
 have hm2:g4 M∣x:=by
  have h1:M.1=(x % 3 == 0):=(by rw[← hp.2];rfl);have h2:M.2=(x % 5 == 0):=(by rw[← hp.2];rfl);dsimp[g4];rw[h1,h2];by_cases h3:x % 3=0 <;> by_cases h5:x % 5=0 <;> simp[h3,h5]
  . exact (by decide:Coprime 3 5).mul_dvd_of_dvd_of_dvd (dmz h3) (dmz h5)
  . exact dmz h3
  . exact dmz h5
 have h12:Coprime (if isOdd then 1 else 2) (g4 M):=(by cases isOdd;exact Coprime.coprime_dvd_right (W3 M) (by decide);exact Nat.coprime_one_left _);exact l.mpr ⟨a6,(Coprime.coprime_dvd_left a3 a4.symm).mul_dvd_of_dvd_of_dvd (h12.mul_dvd_of_dvd_of_dvd hm1 hm2) a9⟩
noncomputable def Mp (p:ℝ) (a d:Bool):ℝ:=if a then (if d then 0 else 1/p) else (if d then 1/p else 1 - 2/p)
noncomputable def M_flow4 (A D:Mask4):ℝ:=Mp 3 A.1 D.1*Mp 5 A.2 D.2
noncomputable def M_tilde4 (N W:ℕ) (A D:Mask4):ℝ:=(N:ℝ)/2*M_flow4 A D - (if A=(false,false) ∧ D=(false,false) then (W:ℝ) else 0)
noncomputable abbrev Mt:=M_tilde4
lemma Qd {p:R} (hp:2<=p) (a d:Bool):0<=Mp p a d:=by
 cases a <;> cases d <;> simp only[Mp,ite_true,ite_false,Bool.false_eq_true]
 . rw[sub_nonneg,div_le_one (by linarith)];exact hp
 . positivity
 . positivity
 . exact le_rfl
lemma Ky (A D:M4):0<=M_flow4 A D:=mul_nonneg (Qd (by norm_num) _ _) (Qd (by norm_num) _ _)
lemma Gf {A D:M4} (h:cm A D=false):M_flow4 A D=0:=by
 rcases A with ⟨a1,a2⟩;rcases D with ⟨d1,d2⟩;dsimp[cm,compatible4,M_flow4,Mp] at h ⊢;cases a1 <;> cases d1 <;> cases a2 <;> cases d2 <;> simp_all
lemma Kt {N W:ℕ} (hWN:10*W<=N) (A D:M4):0<=Mt N W A D:=by
 dsimp[Mt,M_tilde4];split_ifs with h0
 . rw[h0.1,h0.2];norm_num[M_flow4,Mp];linarith [show 10*(W:R)<=N by exact_mod_cast hWN]
 . rw[sub_zero];exact mul_nonneg (af (cn N) (by norm_num)) (Ky A D)
lemma Gg {N W:ℕ} {A D:M4} (h:0 < Mt N W A D):cm A D=true:=by
 by_contra hc;have hz:=Gf (Bool.eq_false_iff.mpr hc);dsimp[Mt,M_tilde4] at h;rw[hz] at h;split_ifs at h <;> linarith [cn W]
lemma sum_mask4 (f:Mask4 → ℝ):(∑ M:Mask4,f M)=∑ b1:Bool,∑ b2:Bool,f (b1,b2):=Fintype.sum_prod_type _
lemma Q9 (A:M4):∑ D:M4,M_flow4 A D=(c4 A:R)/15:=by
 rw[sum_mask4];rcases A with ⟨a1,a2⟩;simp only[M_flow4,Fintype.sum_bool,Mp,c4];cases a1 <;> cases a2 <;> norm_num
lemma Qa (D:M4):∑ A:M4,M_flow4 A D=(c4 D:R)/15:=by
 rw[sum_mask4];rcases D with ⟨d1,d2⟩;simp only[M_flow4,Fintype.sum_bool,Mp,c4];cases d1 <;> cases d2 <;> norm_num
lemma Jf (N W:ℕ) (A:M4):∑ D:M4,Mt N W A D=(c4 A:R)/30*(N:R) - (if A=(false,false) then (W:R) else 0):=by
 simp only[Mt,M_tilde4,sum_sub_distrib,← mul_sum,Q9];rw[sum_mask4];rcases A with ⟨_ | _,_ | _⟩ <;> simp <;> ring
lemma Kz (N W:ℕ) (D:M4):∑ A:M4,Mt N W A D=(c4 D:R)/30*(N:R) - (if D=(false,false) then (W:R) else 0):=by
 simp only[Mt,M_tilde4,sum_sub_distrib,← mul_sum,Qa];rw[sum_mask4];rcases D with ⟨_ | _,_ | _⟩ <;> simp <;> ring
def O_wild4 (N:ℕ):Finset ℕ:=(Icc 1 N).filter fun q=>Nat.Prime q ∧ N < 32*q
abbrev Ow:=O_wild4
def E_wild4 (N:ℕ):Finset ℕ:=((Icc 1 (N/2)).filter fun p=>Nat.Prime p ∧ Nat.sqrt N < p).image (2*·)
abbrev Ew:=E_wild4
def E_wild4_hi (N:ℕ):Finset ℕ:=((Icc 1 (N/2)).filter fun p=>Nat.Prime p ∧ N < 32*p).image (2*·)
abbrev Ewh:=E_wild4_hi
lemma E_wild4_hi_subset {N:ℕ} (hN:1024 ≤ N):E_wild4_hi N⊆E_wild4 N:=by
 intro e he;rcases aH.mp he with ⟨p,hp,rfl⟩;rcases l.mp hp with ⟨a3,hpr,hp32⟩;refine aH.mpr ⟨p,l.mpr ⟨a3,hpr,?_⟩,rfl⟩;have hsq:32<=N.sqrt:=le_sqrt.mpr (by omega);have: 32*N.sqrt<=N:=by nlinarith [sqrt_le N]
 omega
lemma Gx {p:ℕ} (hp:p.Prime) (hp5:5 < p):p % 3≠0/\p % 5≠0:=
 ⟨fun h=>by rcases hp.eq_one_or_self_of_dvd 3 (dmz h) with h1 | h1 <;> omega,
  fun h=>by rcases hp.eq_one_or_self_of_dvd 5 (dmz h) with h1 | h1 <;> omega⟩
lemma O_wild4_subset {N:ℕ} (hN:25000 ≤ N):O_wild4 N⊆parityClass4 N true (false,false):=by
 intro q hq;rcases l.mp hq with ⟨a3,hpr,a4⟩;have h2:q % 2=1:=(by have:=hpr.eq_two_or_odd;omega);obtain ⟨h3,h5⟩:=Gx hpr (by omega);exact l.mpr ⟨a3,by simp[maskOf4,h2,h3,h5]⟩
lemma E_wild4_subset {N:ℕ} (hN:25000 ≤ N):E_wild4 N⊆parityClass4 N false (false,false):=by
 intro e he;rcases aH.mp he with ⟨p,hp,rfl⟩;rcases l.mp hp with ⟨a3,hpr,a4⟩;have:=ag.mp a3;have:158<=N.sqrt:=le_sqrt.mpr (by omega);obtain ⟨h3p,h5p⟩:=Gx hpr (by omega);have h3:(2*p) % 3≠0:=fun h=>h3p (Nat.mod_eq_zero_of_dvd ((by decide:Coprime 3 2).dvd_of_dvd_mul_left (dmz h)));have h5:(2*p) % 5≠0:=fun h=>h5p (Nat.mod_eq_zero_of_dvd ((by decide:Coprime 5 2).dvd_of_dvd_mul_left (dmz h)));exact l.mpr ⟨ag.mpr ⟨by omega,by omega⟩,by simp[maskOf4,Nat.mul_mod_right,h3,h5]⟩
def O'_class4 (N:ℕ) (O_safe:Finset ℕ) (A:Mask4):Finset ℕ:=
 if A=(false,false) then parityClass4 N true A \ O_safe else parityClass4 N true A
abbrev Oc4:=O'_class4
def E'_class4 (N:ℕ) (E_safe:Finset ℕ) (D:Mask4):Finset ℕ:=
 if D=(false,false) then parityClass4 N false D \ E_safe else parityClass4 N false D
abbrev Ec4:=E'_class4
lemma Jd {N:ℕ} {isOdd:Bool} {A B:M4} (a3:A≠B):Disjoint (pc4 N isOdd A) (pc4 N isOdd B):=
 X.mpr fun _ hA hB=>by
  have h1:=(l.mp hA).2;have h2:=(l.mp hB).2;simp only[Bool.and_eq_true,beq_iff_eq] at h1 h2
  exact a3 (h1.2.symm.trans h2.2)
lemma J9 {N:ℕ} {isOdd:Bool} {S:Finset ℕ} {A B:M4} (a3:A≠B):Disjoint (if A=(false,false) then pc4 N isOdd A \ S else pc4 N isOdd A) (if B=(false,false) then pc4 N isOdd B \ S else pc4 N isOdd B):=
 (Jd a3).mono (by split_ifs <;> [exact sdiff_subset;exact Finset.Subset.rfl]) (by split_ifs <;> [exact sdiff_subset;exact Finset.Subset.rfl])
lemma K1 {N:ℕ} {O_safe:Finset ℕ} {A B:M4} (a3:A≠B):Disjoint (Oc4 N O_safe A) (Oc4 N O_safe B):=J9 a3
lemma K2 {N:ℕ} {E_safe:Finset ℕ} {A B:M4} (a3:A≠B):Disjoint (Ec4 N E_safe A) (Ec4 N E_safe B):=J9 a3
lemma Jg {N:ℕ} {isOdd:Bool} {S:Finset ℕ} (hS:S⊆pc4 N isOdd (false,false)):univ.biUnion (fun M=>if M=(false,false) then pc4 N isOdd M \ S else pc4 N isOdd M)=((Icc 1 N).filter fun x=>x % 2=if isOdd then 1 else 0) \ S:=by
 ext x;simp only[ab,O,true_and,a7,l];constructor
 . rintro ⟨M,hx⟩;split_ifs at hx with hM
   . rcases a7.mp hx with ⟨a4,a3⟩;rcases l.mp a4 with ⟨hI,hp⟩;simp only[Bool.and_eq_true,beq_iff_eq] at hp;exact ⟨⟨hI,hp.1⟩,a3⟩
   . rcases l.mp hx with ⟨hI,hp⟩;simp only[Bool.and_eq_true,beq_iff_eq] at hp;refine ⟨⟨hI,hp.1⟩,fun a3=>hM ?_⟩;have h0:=(l.mp (hS a3)).2;simp only[Bool.and_eq_true,beq_iff_eq] at h0;exact hp.2.symm.trans h0.2
 . rintro ⟨⟨hI,hp⟩,a3⟩;refine ⟨maskOf4 x,?_⟩;split_ifs <;> [exact a7.mpr ⟨l.mpr ⟨hI,by simp[hp]⟩,a3⟩;exact l.mpr ⟨hI,by simp[hp]⟩]
lemma K6 {N:ℕ} {O_safe:Finset ℕ} (hN:25000<=N) (hO:O_safe⊆Ow N):univ.biUnion (Oc4 N O_safe)=oL N \ O_safe:=by
 rw[show univ.biUnion (O'_class4 N O_safe)=((Icc 1 N).filter fun x=>x % 2=1) \ O_safe from
  Jg (hO.trans (O_wild4_subset hN))]
 ext y;simp[mem_oddLabels,and_assoc]
lemma K7 {N:ℕ} {E_safe:Finset ℕ} (hN:25000<=N) (hE:E_safe⊆Ew N):univ.biUnion (Ec4 N E_safe)=eL N \ E_safe:=by
 rw[show univ.biUnion (E'_class4 N E_safe)=((Icc 1 N).filter fun x=>x % 2=0) \ E_safe from
  Jg (hE.trans (E_wild4_subset hN))]
 ext e;simp[mem_evenLabels,and_assoc]
lemma E'_class4_sum_card {N W:ℕ} {E_safe:Finset ℕ} (hN:25000 ≤ N) (hE_sub:E_safe⊆E_wild4 N) (hE_card:E_safe.card=W):W+∑ D:Mask4,(E'_class4 N E_safe D).card=N/2:=by
 have hsub:E_safe⊆eL N:=fun e he=>by have hp:=l.mp (E_wild4_subset hN (hE_sub he));have ha:=ag.mp hp.1;have h2:=hp.2;simp only[Bool.and_eq_true,beq_iff_eq] at h2;exact mem_evenLabels.mpr ⟨ha.1,ha.2,h2.1⟩
 rw[← card_biUnion (fun _ _ _ _ a3=>K2 a3),K7 hN hE_sub,
  csd hsub,card_evenLabels,hE_card]
 have:=C hsub;rw[card_evenLabels,hE_card] at this;omega
lemma one_prime_gt_div32 {N e q₁ q₂:ℕ} (hN:1025 ≤ N) (he_pos:0 < e) (he:e ≤ N) (hq1:Nat.Prime q₁ ∧ N < 32*q₁) (hq2:Nat.Prime q₂ ∧ N < 32*q₂) (hd1:q₁∣e) (hd2:q₂∣e):q₁=q₂:=by
 by_contra hne;have hcop:=hq1.1.coprime_iff_not_dvd.mpr fun hd=>hne ((prime_dvd_prime_iff_eq hq1.1 hq2.1).mp hd);have hmul:=le_of_dvd he_pos (hcop.mul_dvd_of_dvd_of_dvd hd1 hd2);have:1024*N < (32*q₁)*(32*q₂):=by nlinarith [hq1.2,hq2.2]
 have:1024*(q₁*q₂)<=1024*N:=mul_le_mul_left 1024 (hmul.trans he);linarith
lemma K8 {N e p₁ p₂:ℕ} (a3:0 < e) (he:e<=N) (hp1:p₁.Prime/\N.sqrt < p₁) (hp2:p₂.Prime/\N.sqrt < p₂) (hd1:p₁∣e) (hd2:p₂∣e):p₁=p₂:=by
 by_contra hne;have hcop:=hp1.1.coprime_iff_not_dvd.mpr fun hd=>hne ((prime_dvd_prime_iff_eq hp1.1 hp2.1).mp hd);have hmul:=le_of_dvd a3 (hcop.mul_dvd_of_dvd_of_dvd hd1 hd2);have hsq:N < (N.sqrt+1)*(N.sqrt+1):=Nat.lt_succ_sqrt N;have:(N.sqrt+1)*(N.sqrt+1)<=p₁*p₂:=Nat.mul_le_mul (by omega) (by omega);omega
lemma exists_col_cut (m n target:ℕ) (ht:target ≤ (V_set m n).card):∃ c ≤ m*n,(V_lt m n c).card=target:=by
 have hN:V_lt m n (m*n)=V_set m n:=(by ext p;simp[V_lt,colIdx_lt]);have hex:∃ c ≤ m*n,target<=(V_lt m n c).card:=⟨m*n,le_rfl,hN ▸ ht⟩
 classical
 let k:=Nat.find hex;have a3:=Nat.find_spec hex;refine ⟨k,a3.1,le_antisymm ?_ a3.2⟩;by_cases hk0:k=0
 . simp[hk0,V_lt]
 . have: (V_lt m n (k - 1)).card < target:=by
    by_contra hge;exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega,by omega⟩
   have hsub:V_lt m n k⊆insert (Qr m n (k - 1) (by omega)) (V_lt m n (k - 1)):=fun p hp=>by
    rcases l.mp hp with ⟨a4,a5⟩;by_cases hlast:colIdx p=k - 1
    . exact mem_insert.mpr (.inl (Jz (by rw[hlast,G3])))
    . exact mem_insert_of_mem (l.mpr ⟨a4,by omega⟩)
   have:=(C hsub).trans (card_insert_le _ _);omega
lemma Ge {m n:ℕ} (σ:V_set m n ≃ eL (m*n)) {T:Finset ℕ} {S:Finset (GP m n)} {B:Finset (GP m n)} (hB:∀ u∈S,u ∉ nbrSet σ T->∃ v∈B,gridAdj m n u v):(S \ (nbrSet σ T∩S)).card<=4*B.card:=by
 have hsub:S \ (nbrSet σ T∩S)⊆B.biUnion (gN m n):=fun u hu=>by rcases a7.mp hu with ⟨huS,huN⟩;obtain ⟨v,hvB,hadj⟩:=hB u huS fun h=>huN (mem_inter.mpr ⟨h,huS⟩);exact ab.mpr ⟨v,hvB,mem_gridNbr3.mpr (gridAdj_symm hadj)⟩
 exact (C hsub).trans <| card_biUnion_le.trans <|
  (sum_le_sum fun v _=>card_gridNeighbors_le m n v).trans (by simp[mul_comm])
open Classical in
lemma J2 {m n:ℕ} (_hm:3<=m) (hN:25000<=m*n) {O_safe:Finset ℕ} (hO_sub:O_safe⊆Ow (m*n)) (hO_card:65<=O_safe.card) (σ:V_set m n ≃ eL (m*n)) {T:Finset ℕ} (hT_sub:T⊆oL (m*n)) (hT_ne:(T∩O_safe).Nonempty):T.card<=(nbrSet σ T).card:=by
 let N:=m*n;by_cases hT_small:T.card<=(U_set m n).card - 60
 . obtain ⟨q,hq⟩:=hT_ne;rcases mem_inter.mp hq with ⟨c7,c5⟩;have b6:=l.mp (hO_sub c5);let a8:=(eL N).filter fun e=>q∣e
   have: a8.card<=15:=by
    have hsub:a8⊆(Icc 1 (N/(2*q))).image (2*q*·):=fun e he=>by
     rcases l.mp he with ⟨c6,c8⟩;rcases mem_evenLabels.mp c6 with ⟨he1,c9,he2⟩;have hcop:Coprime 2 q:=(b6.2.1.coprime_iff_not_dvd.mpr fun hd=>by rcases prime_two.eq_one_or_self_of_dvd q hd with h1 | h1 <;> omega).symm
     obtain ⟨k,rfl⟩:=hcop.mul_dvd_of_dvd_of_dvd (dmz he2) c8;exact aH.mpr ⟨k,ag.mpr ⟨Nat.pos_of_ne_zero fun hk=>by simp[hk] at he1,(Nat.le_div_iff_mul_le (by omega)).mpr (by rw[mul_comm];exact c9)⟩,rfl⟩
    have:N/(2*q)<=15:=(Nat.div_le_iff_le_mul (by omega)).mpr (by omega);exact (C hsub).trans (card_image_le.trans (by simp[card_Icc];omega))
   let b0:=a8.biUnion fun e=>if he:e∈eL N then {(σ.symm ⟨e,he⟩).val} else ∅;have: b0.card<=15:=(card_biUnion_le.trans <| (sum_le_sum fun _ _=>(by split_ifs <;> simp:_<=1)).trans (by simp;omega))
   have b1:=Ge σ (T:=T) (S:=U_set m n) (B:=b0) fun u huU huN=>by
    obtain ⟨v,hvV,hadj,hnc⟩:=by_contra fun hall:¬ ∃ v,∃ hv:v∈V_set m n,gridAdj m n u v/\¬ Coprime q (σ ⟨v,hv⟩).val=>by push Not at hall;exact huN (l.mpr ⟨huU,q,c7,hall⟩)
    have a3:=(σ ⟨v,hvV⟩).2;refine ⟨v,ab.mpr ⟨(σ ⟨v,hvV⟩).val,l.mpr ⟨a3,b6.2.1.dvd_iff_not_coprime.mpr hnc⟩,?_⟩,hadj⟩;rw[dif_pos a3,show (σ.symm ⟨(σ ⟨v,hvV⟩).val,a3⟩).val=v by simp];exact Finset.mem_singleton_self _
   have hns:nbrSet σ T⊆U_set m n:=filter_subset _ _;rw[Finset.inter_eq_left.mpr hns,csd hns] at b1;omega
 . have b9:(oL N).card=(U_set m n).card:=by rw[card_oddLabels,card_U_set]
   have: 6<=(T∩O_safe).card:=by
    have c3:O_safe⊆oL N:=fun y hy=>by have hp:=l.mp (O_wild4_subset (by omega) (hO_sub hy));have ha:=ag.mp hp.1;have h2:=hp.2;simp only[Bool.and_eq_true,beq_iff_eq] at h2;exact mem_oddLabels.mpr ⟨ha.1,ha.2,h2.1⟩
    have:=C (Finset.sdiff_subset_sdiff c3 (Finset.Subset.refl T));have:=Finset.card_sdiff_add_card_inter O_safe T;rw[csd hT_sub,b9] at *;rw[Finset.inter_comm];omega
   have a9:nbrSet σ T=U_set m n:=by
    ext u;simp only[nbrSet,l];refine ⟨fun h=>h.1,fun huU=>⟨huU,?_⟩⟩;let a6:=(T∩O_safe).filter fun q=>∃ v,∃ hv:v∈V_set m n,gridAdj m n u v/\¬ Coprime q (σ ⟨v,hv⟩).val;let fV:(GP m n)->Finset ℕ:=fun v=>if hv:v∈V_set m n then O_safe.filter fun q=>q∣(σ ⟨v,hv⟩).val else ∅;have a4:a6⊆(gN m n u).biUnion fV:=fun q hq=>by rcases l.mp hq with ⟨a5,v,hvV,hadj,hnc⟩;have b8:=(mem_inter.mp a5).2;refine ab.mpr ⟨v,mem_gridNbr3.mpr hadj,?_⟩;dsimp[fV];rw[dif_pos hvV];exact l.mpr ⟨b8,(l.mp (hO_sub b8)).2.1.dvd_iff_not_coprime.mpr hnc⟩
    have: a6.card<=4:=(C a4).trans <| card_biUnion_le.trans <|
     (sum_le_sum fun v _=>by
      dsimp[fV];split_ifs with hv
      . rw[card_le_one];intro q1 b2 q2 b7;have b3:=mem_evenLabels.mp (σ ⟨v,hv⟩).2;exact one_prime_gt_div32 (by omega) b3.1 b3.2.1 (l.mp (hO_sub (l.mp b2).1)).2 (l.mp (hO_sub (l.mp b7).1)).2 (l.mp b2).2 (l.mp b7).2
      . simp).trans (by simpa using card_gridNeighbors_le m n u)
    have hsub:a6⊆T∩O_safe:=filter_subset _ _;obtain ⟨q,hq⟩:=card_pos.mp (by rw[csd hsub];have:=C hsub;omega:0 < ((T∩O_safe) \ a6).card);rcases a7.mp hq with ⟨a5,b4⟩;exact ⟨q,(mem_inter.mp a5).1,fun v hv hadj=>by_contra fun hnc=>b4 (l.mpr ⟨a5,v,hv,hadj,hnc⟩)⟩
   rw[a9,← b9];exact C hT_sub
open Classical in
lemma Qb {m n c₁ c₂:ℕ} (_hm:0 < m) {E_safe:Finset ℕ} (hE_sub:E_safe⊆Ew (m*n)) (σ:V_set m n ≃ eL (m*n)) (hV_safe:∀ v,(hv:v∈V_set m n)->c₁<=colIdx v->colIdx v < c₂->(σ ⟨v,hv⟩).val∈E_safe) {T:Finset ℕ} (hT_sub:T⊆oL (m*n)) (hT_ne:T.Nonempty):(U_slice m n (c₁+m) (c₂ - m)).card - 4<=(nbrSet σ T∩U_slice m n (c₁+m) (c₂ - m)).card:=by
 obtain ⟨y,hyT⟩:=hT_ne;have hyO:=mem_oddLabels.mp (hT_sub hyT);let a3:=(V_set m n).filter fun v=>∃ (hv:v∈V_set m n),c₁<=colIdx v/\colIdx v < c₂/\¬ Coprime y (σ ⟨v,hv⟩).val
 have b0:a3.card<=1:=by
  rw[card_le_one];intro v1 hv1 v2 hv2;rcases l.mp hv1 with ⟨_,hv1V,a8,a6,hnc1⟩;rcases l.mp hv2 with ⟨_,hv2V,a9,b1,hnc2⟩;obtain ⟨p1,hp1f,he1⟩:=aH.mp (hE_sub (hV_safe v1 hv1V a8 a6));obtain ⟨p2,hp2f,he2⟩:=aH.mp (hE_sub (hV_safe v2 hv2V a9 b1));have hp1w:=l.mp hp1f;have hp2w:=l.mp hp2f;have hd:∀ p (heq:ℕ),¬ Coprime y heq->p.Prime->2*p=heq->p∣y:=fun p heq hnc hpr a5=>by have hc2:Coprime y 2:=((by decide:Nat.Prime 2).coprime_iff_not_dvd.mpr (by omega)).symm;have:¬ Coprime y (2*p):=a5 ▸ hnc;rw[Nat.coprime_mul_iff_right] at this;exact hpr.dvd_iff_not_coprime.mpr fun h=>this ⟨hc2,h.symm⟩
  have hpeq:=K8 hyO.1 hyO.2.1 hp1w.2 hp2w.2 (hd p1 _ hnc1 hp1w.2.1 he1) (hd p2 _ hnc2 hp2w.2.1 he2);exact congrArg Subtype.val (σ.injective (Subtype.ext (he1.symm.trans (by rw[hpeq,he2]))))
 have a4:=Ge σ (T:=T) (S:=U_slice m n (c₁+m) (c₂ - m)) (B:=a3) fun u huS huN=>by
  rcases l.mp huS with ⟨huU,_⟩;obtain ⟨v,hvV,hadj,hnc⟩:=by_contra fun hall:¬ ∃ v,∃ hv:v∈V_set m n,gridAdj m n u v/\¬ Coprime y (σ ⟨v,hv⟩).val=>by push Not at hall;exact huN (l.mpr ⟨huU,y,hyT,hall⟩)
  have:=gridAdj_colIdx_diff_le hadj;exact ⟨v,l.mpr ⟨hvV,hvV,by omega,by omega,hnc⟩,hadj⟩
 rw[csd isr] at a4;omega
def U_strip4 (m n c₁ c₂ c₃ c₄:ℕ) (D:Mask4):Finset (Fin m × Fin n):=
 match D with
 | (false,true)=>U_slice m n 0 c₁
 | (false,false)=>U_slice m n c₂ (c₃ - m)
 | (true,false)=>U_slice m n c₃ (c₄ - m)
 | (true,true)=>U_slice m n c₄ (m*n)
lemma G7 {m n a1 b1 a2 b2:ℕ} (h:b1<=a2\/b2<=a1):Disjoint (U_slice m n a1 b1) (U_slice m n a2 b2):=
 X.mpr fun _ h1 h2=>by have:=(l.mp h1).2;have:=(l.mp h2).2;omega
lemma G1 {m n a b c:ℕ} (hab:a<=b) (hbc:b<=c):(V_slice m n a c).card=(V_slice m n a b).card+(V_slice m n b c).card:=by
 have hu:V_slice m n a c=V_slice m n a b∪V_slice m n b c:=by
  ext p;simp only[V_slice,mem_union,l];constructor
  . rintro ⟨hp,ha,hc⟩;by_cases hb':colIdx p < b;exact .inl ⟨hp,ha,hb'⟩;exact .inr ⟨hp,by omega,hc⟩
  . rintro (⟨hp,ha,hb'⟩ | ⟨hp,hb',hc⟩) <;> exact ⟨hp,by omega,by omega⟩
 rw[hu,card_union_of_disjoint (X.mpr fun _ h1 h2=>by have:=(l.mp h1).2;have:=(l.mp h2).2;omega)]
lemma Jh {m n a b:ℕ} (hm:0 < m) (hab:a+m<=b) (hb:b<=m*n):(V_slice m n a b).card<=(U_slice m n a (b - m)).card+m/2+3:=by
 have hle:=abs_le.mp (card_U_slice_sub_V_slice (m:=m) (n:=n) hm (by omega:a<=b - m) (by omega));have a3:=card_V_slice_le_half_add (m:=m) (n:=n) (a:=b - m) (b:=b) hm (by omega) hb;rw[show b - (b - m)=m by omega] at a3;have hp:=G1 (m:=m) (n:=n) (by omega:a<=b - m) (by omega:b - m<=b);omega
lemma Ga {N W:ℕ} {isOdd:Bool} {S:Finset ℕ} (hS:S⊆pc4 N isOdd (false,false)) (hSc:S.card=W) (M:M4):
 |((if M=(false,false) then pc4 N isOdd M \ S else pc4 N isOdd M).card:ℝ) -
  (if isOdd then ∑ D:M4,Mt N W M D else ∑ A:M4,Mt N W A M)|<=c4 M:=by
 have hc:=crt_div_class_card4 N 1 (by norm_num) (by norm_num) isOdd M;have hf:(pc4 N isOdd M).filter (fun x=>1∣x)=pc4 N isOdd M:=(by ext;simp);have hd:(c4 M:R)/30*N/((1:ℕ):R)=(c4 M:R)/30*N:=(by norm_num);rw[hf,hd] at hc
 have heq:((if M=(false,false) then pc4 N isOdd M \ S else pc4 N isOdd M).card:R) -
  (if isOdd then ∑ D:M4,Mt N W M D else ∑ A:M4,Mt N W A M) =
  ((pc4 N isOdd M).card:R) - (c4 M:R)/30*N:=by
  cases isOdd <;> simp only[ite_true,ite_false,Bool.false_eq_true,Kz,Jf] <;>
  . split_ifs with hM
    . have hs:S⊆pc4 N _ M:=hM ▸ hS;rw[csd hs,cast_sub (C hs),hSc];ring
    . ring
 rwa[heq]
lemma Kq {m n a b e:ℕ} (hm:0 < m) (hab:a<=b) (hb:b<=m*n) (he:e=(V_slice m n a b).card):(e:R) - (U_slice m n a b).card<=2:=by
 have:=abs_le.mp (card_U_slice_sub_V_slice hm hab hb);exact_mod_cast (by omega:(e:ℤ) - (U_slice m n a b).card<=2)
lemma Kr {m n a b e:ℕ} (hm:0 < m) (hab:a+m<=b) (hb:b<=m*n) (he:e=(V_slice m n a b).card):(e:ℝ) - (U_slice m n a (b - m)).card<=(m:ℝ)/2+3:=by
 have:=Jh hm hab hb;have hm2:((m/2:ℕ):R)<=(m:R)/2:=(le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast dml m 2);have h1:(e:R)<=(U_slice m n a (b - m)).card+((m/2:ℕ):R)+3:=(by exact_mod_cast (by omega:e<=(U_slice m n a (b - m)).card+m/2+3));linarith
lemma Qg {m n c₁ c₂ c₃ c₄:ℕ} (hm:3<=m) (hc₁:c₁+2*m<=c₂) (hc₂:c₂+m<=c₃) (hc₃:c₃+m<=c₄) (_hc₄:c₄<=m*n) (S0:Finset (GP m n)):((S0∩U_slice m n (c₁+m) (c₂ - m)).card:ℝ)+∑ D:M4,((S0∩U_strip4 m n c₁ c₂ c₃ c₄ D).card:ℝ)<=(S0.card:ℝ):=by
 let Sall:Option M4->Finset (GP m n)
  | none=>S0∩U_slice m n (c₁+m) (c₂ - m)
  | some D=>S0∩U_strip4 m n c₁ c₂ c₃ c₄ D
 have hdisj:Pairwise (Function.onFun Disjoint Sall):=fun o1 o2 a3=>by
  rcases o1 with _ | ⟨a1,a2⟩ <;> rcases o2 with _ | ⟨b1,b2⟩
  . exact absurd rfl a3
  . cases b1 <;> cases b2 <;> dsimp only[Sall,U_strip4] <;> exact (G7 (by omega)).mono isr isr
  . cases a1 <;> cases a2 <;> dsimp only[Sall,U_strip4] <;> exact (G7 (by omega)).mono isr isr
  . cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> dsimp only[Sall,U_strip4] <;>
     first | exact absurd rfl a3 | exact (G7 (by omega)).mono isr isr
 have hsub:univ.biUnion Sall⊆S0:=fun u hu=>by rcases ab.mp hu with ⟨o,_,a4⟩;rcases o with _ | D <;> exact (mem_inter.mp a4).1
 have hc:(∑ o:Option M4,((Sall o).card:R))<=S0.card:=(by exact_mod_cast (by rw[← card_biUnion fun _ _ _ _ a3=>hdisj a3];exact C hsub:∑ o,(Sall o).card<=S0.card));rwa[Fintype.sum_option] at hc
lemma Gq {u a b c:R} (a4:0<=u) (a3:u<=1) (hc:0<=c) (h:a - b<=c):u*a - u*b<=c:=by
 rw[← mul_sub];by_cases hp:0<=a - b
 . exact (mul_le_mul a3 h hp (by norm_num)).trans (one_mul _).le
 . exact (mul_nonpos_of_nonneg_of_nonpos a4 (le_of_not_ge hp)).trans hc
lemma Qh {N W:ℕ} (hN:25000<=N) (hWN:10*W<=N) {O_safe:Finset ℕ} (a3:∀ A:M4,|((Oc4 N O_safe A).card:ℝ) - ∑ D:M4,Mt N W A D|<=c4 A) (A:M4):0 < (Oc4 N O_safe A).card:=by
 have h1:=(abs_le.mp (a3 A)).1;rw[Jf] at h1;have a5:(25000:R)<=N:=(by exact_mod_cast hN);have a4:10*(W:R)<=N:=by exact_mod_cast hWN
 exact_mod_cast (show (0:R) < (Oc4 N O_safe A).card by
  split_ifs at h1 with hA
  . subst hA;norm_num[c4] at h1;linarith only [h1,a5,a4]
  . have:(1:R)<=c4 A:=by exact_mod_cast c4_pos A
    have:(c4 A:R)<=8:=by exact_mod_cast c4_le_8 A
    nlinarith only [h1,‹(1:R)<=c4 A›,‹(c4 A:R)<=8›,a5])
lemma Ke {m n W c₁ c₂:ℕ} (hm:3<=m) (hc₁:c₁+2*m<=c₂) (hc₂:c₂<=m*n) (a3:(V_slice m n c₁ c₂).card=W) {E_safe:Finset ℕ} (hE_sub:E_safe⊆Ew (m*n)) (σ:V_set m n ≃ eL (m*n)) (hV_safe:∀ v,(hv:v∈V_set m n)->c₁<=colIdx v->colIdx v < c₂->(σ ⟨v,hv⟩).val∈E_safe) {T:Finset ℕ} (hT_sub:T⊆oL (m*n)) (hT_ne:T.Nonempty):(W:ℝ) - m - 8<=((nbrSet σ T∩U_slice m n (c₁+m) (c₂ - m)).card:ℝ):=by
 let U_safe:=U_slice m n (c₁+m) (c₂ - m);have h1:=Qb (by omega:0 < m) hE_sub σ hV_safe hT_sub hT_ne;have:=card_V_slice_le_half_add (m:=m) (n:=n) (by omega) (by omega:c₁<=c₁+m) (by omega);have:=card_V_slice_le_half_add (m:=m) (n:=n) (by omega) (by omega:c₂ - m<=c₂) (by omega);have:=abs_le.mp (card_U_slice_sub_V_slice (m:=m) (n:=n) (by omega) (by omega:c₁+m<=c₂ - m) (by omega));have:=G1 (m:=m) (n:=n) (by omega:c₁<=c₁+m) (by omega:c₁+m<=c₂);have:=G1 (m:=m) (n:=n) (by omega:c₁+m<=c₂ - m) (by omega:c₂ - m<=c₂)
 have hUc:(W:R) - m - 8<=((U_safe.card - 4:ℕ):R):=by
  by_cases hge:4<=U_safe.card
  . rw[cast_sub hge];exact_mod_cast (by dsimp[U_safe] at *;omega:(W:ℤ) - m - 8<=U_safe.card - 4)
  . linarith [cn (U_safe.card - 4),show (W:R)<=m+8 by exact_mod_cast (by dsimp[U_safe] at *;omega:W<=m+8)]
 exact hUc.trans (by exact_mod_cast h1)
lemma global_flow_hall_reduction4 {m n W:ℕ} (hm:3 ≤ m) (_hmn:m ≤ n) (hN:25000 ≤ m*n) (hWN:10*W ≤ m*n) {O_safe E_safe:Finset ℕ} (hO_sub:O_safe⊆O_wild4 (m*n)) (hO_card:O_safe.card=W) (hW65:65 ≤ W) (hE_sub:E_safe⊆E_wild4 (m*n)) (hE_card:E_safe.card=W) {c₁ c₂ c₃ c₄:ℕ} (_hc₁:c₁ ≤ c₂) (hc₂:c₂+m ≤ c₃) (hc₃:c₃+m ≤ c₄) (hc₄:c₄ ≤ m*n) (hc_safe:c₁+2*m ≤ c₂) (hV01:(V_slice m n 0 c₁).card=(E'_class4 (m*n) E_safe (false,true)).card) (hVsafe:(V_slice m n c₁ c₂).card=W) (hV00:(V_slice m n c₂ c₃).card=(E'_class4 (m*n) E_safe (false,false)).card) (hV10:(V_slice m n c₃ c₄).card=(E'_class4 (m*n) E_safe (true,false)).card) (hV11:(V_slice m n c₄ (m*n)).card=(E'_class4 (m*n) E_safe (true,true)).card) (σ:V_set m n ≃ evenLabels (m*n)) (hV_safe:∀ v,(hv:v∈V_set m n) → c₁ ≤ colIdx v → colIdx v < c₂ → (σ ⟨v,hv⟩).val∈E_safe) (ε:Mask4 → Mask4 → ℝ) (hε_bounds:∀ A D,compatible4 A D=true → 0 ≤ ε A D ∧ ε A D ≤ 1) (hD_hall:∀ D A:Mask4,compatible4 A D=true → ∀ T_A⊆O'_class4 (m*n) O_safe A,(((T_A.card:ℝ)/((O'_class4 (m*n) O_safe A).card:ℝ)) - ε A D)*((U_strip4 m n c₁ c₂ c₃ c₄ D).card:ℝ) ≤ ((nbrSet σ T_A∩U_strip4 m n c₁ c₂ c₃ c₄ D).card:ℝ)) (hBudget:(∑ A:Mask4,∑ D:Mask4,if compatible4 A D=true then ε A D*M_tilde4 (m*n) W A D else 0)+2*(m:ℝ)+48 ≤ (W:ℝ)):∀ T⊆oddLabels (m*n),T.card ≤ (nbrSet σ T).card:=by
 let N:=m*n;intro T hT_sub;classical
 by_cases hT0:T=∅;· subst hT0;simp
 by_cases hTs:(T∩O_safe).Nonempty;· exact J2 hm hN hO_sub (hO_card ▸ hW65) σ hT_sub hTs
 have hT_ne:T.Nonempty:=nonempty_iff_ne_empty.mpr hT0;have b4:T⊆oL N \ O_safe:=Finset.subset_sdiff.mpr ⟨hT_sub,Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hTs)⟩;let Us:=U_strip4 m n c₁ c₂ c₃ c₄;let Os:=Oc4 N O_safe;let Ms:=Mt N W;let Tp:M4->Finset ℕ:=fun A=>T∩Os A
 have b6:T.card=∑ A:M4,(Tp A).card:=by
  have c8:T=univ.biUnion Tp:=by
   ext y;simp only[Tp,ab,O,true_and,mem_inter]
   exact ⟨fun hy=>by have hyS:=b4 hy;rw[← K6 hN hO_sub,ab] at hyS;obtain ⟨A,_,hyA⟩:=hyS;exact ⟨A,hy,hyA⟩,
    fun ⟨_,hy,_⟩=>hy⟩
  conv_lhs=>rw[c8]
  exact card_biUnion fun _ _ _ _ c3=>(K1 c3).mono isr isr
 have b3:∀ D:M4,|((Ec4 N E_safe D).card:R) - ∑ A:M4,Ms A D|<=c4 D:=fun D=>by dsimp[Ec4,E'_class4,Ms];exact Ga (Finset.Subset.trans hE_sub (E_wild4_subset hN)) hE_card D
 have a5:∀ A:M4,|((Os A).card:R) - ∑ D:M4,Ms A D|<=c4 A:=fun A=>by dsimp[Os,Oc4,O'_class4,Ms];exact Ga (Finset.Subset.trans hO_sub (O_wild4_subset hN)) hO_card A
 have b1:∀ A:M4,0 < (Os A).card:=Qh hN hWN a5;let α:M4->R:=fun A=>((Tp A).card:R)/((Os A).card:R);have hα:∀ A,0<=α A/\α A<=1:=fun A => ⟨by positivity,(div_le_one (by exact_mod_cast b1 A)).mpr (cl (C isr))⟩;let SA:M4->Finset M4:=fun D=>univ.filter fun A=>cm A D=true;have c5:∀ D,(SA D).Nonempty:=fun D=>⟨(false,false),l.mpr ⟨O _,J6 D⟩⟩;let f:M4->R:=fun D=>max 0 ((SA D).sup' (c5 D) fun A=>α A - ε A D)
 have b8:∀ D,0<=f D/\f D<=1:=fun D =>
  ⟨le_max_left _ _,max_le (by norm_num) (Finset.sup'_le _ _ fun A hA=>by linarith [(hα A).2,(hε_bounds A D (l.mp hA).2).1])⟩
 have b0:∀ D:M4,f D*((Us D).card:R)<=((nbrSet σ T∩Us D).card:R):=fun D=>by
  by_cases hf0:f D=0
  . rw[hf0,zero_mul];positivity
  . obtain ⟨Am,hAm,hAeq⟩:=Finset.exists_mem_eq_sup' (c5 D) fun A=>α A - ε A D;have hf_eq:f D=α Am - ε Am D:=by have c7:f D=max 0 ((SA D).sup' (c5 D) fun A=>α A - ε A D):=rfl;rw[c7,hAeq];rcases max_choice 0 (α Am - ε Am D) with hm | hm;exact absurd (c7.symm ▸ hAeq ▸ hm) hf0;exact hm
    have hsub:nbrSet σ (Tp Am)∩Us D⊆nbrSet σ T∩Us D:=fun u hu=>by rcases mem_inter.mp hu with ⟨huN,d3⟩;rcases l.mp huN with ⟨huU,y,hyT,hcop⟩;exact mem_inter.mpr ⟨l.mpr ⟨huU,y,(mem_inter.mp hyT).1,hcop⟩,d3⟩
    rw[hf_eq];exact (hD_hall D Am (l.mp hAm).2 (Tp Am) isr).trans (cl (C hsub))
 have a6:(W:R) - m - 8<=((nbrSet σ T∩U_slice m n (c₁+m) (c₂ - m)).card:R):=Ke hm hc_safe (by omega) hVsafe hE_sub σ hV_safe hT_sub hT_ne;have b7:=Qg hm hc_safe hc₂ hc₃ hc₄ (nbrSet σ T);let a4:M4->R:=fun D=>(c4 D:R)+match D with | (false,true)=>2 | (false,false)=>(m:R)/2+3 | (true,false)=>(m:R)/2+3 | (true,true)=>2
 have a8:∀ D:M4,((Ec4 N E_safe D).card:R) - ((Us D).card:R)<=a4 D - c4 D:=fun D=>by
  rcases D with ⟨_ | _,_ | _⟩ <;> dsimp[Us,U_strip4,a4]
  . exact (Kr (by omega) hc₂ (by omega) hV00.symm).trans_eq (by ring)
  . exact (Kq (by omega) (by omega) (by omega) hV01.symm).trans_eq (by ring)
  . exact (Kr (by omega) hc₃ hc₄ hV10.symm).trans_eq (by ring)
  . exact (Kq (by omega) hc₄ le_rfl hV11.symm).trans_eq (by ring)
 have a3:=sum_le_sum (s:=(univ:Finset M4)) fun D _ =>
  Gq (b8 D).1 (b8 D).2 (by rcases D with ⟨_ | _,_ | _⟩ <;> dsimp only[a4,c4] <;> positivity)
   (by linarith only [(abs_le.mp (b3 D)).1,a8 D]:(∑ A:M4,Ms A D) - ((Us D).card:R)<=a4 D)
 have c6:∑ D:M4,a4 D=(m:R)+25:=(by dsimp[a4];rw[sum_mask4];simp only[Fintype.sum_bool,c4,ite_true,ite_false,Bool.false_eq_true];norm_num;ring);rw[sum_sub_distrib,c6] at a3
 have hsum1:(∑ A:M4,α A*∑ D:M4,Ms A D) -
  ∑ A:M4,∑ D:M4,(if cm A D=true then ε A D*Ms A D else 0) <=
  ∑ D:M4,f D*(∑ A:M4,Ms A D):=by
  simp_rw [mul_sum];conv_rhs=>rw[sum_comm]
  rw[← sum_sub_distrib];refine sum_le_sum fun A _=>?_;rw[← sum_sub_distrib];refine sum_le_sum fun D _=>?_;have hM:=Kt hWN A D;by_cases hc:cm A D=true
  . have hle:=V ((Finset.le_sup' (fun A'=>α A' - ε A' D) (l.mpr ⟨O _,hc⟩)).trans (le_max_right _ _):α A - ε A D<=f D) hM;simp only[hc,↓reduceIte];linarith only [hle]
  . have d0:Ms A D=0:=(by by_contra c3;exact hc (Gg (lt_of_le_of_ne hM (Ne.symm c3))));simp[hc,d0]
 have a9:=sum_le_sum (s:=(univ:Finset M4)) fun A _=>by have hm:α A*(Os A).card=(Tp A).card:=(by dsimp[α];field_simp [(cast_pos.mpr (b1 A)).ne']);have h1:=Gq (hα A).1 (hα A).2 (by positivity) (abs_le.mp (a5 A)).2;rw[hm] at h1;exact h1
 have b9:∑ A:M4,(c4 A:R)=15:=(by rw[sum_mask4];simp[c4];norm_num);rw[sum_sub_distrib,b9] at a9;have c9:(T.card:R)=∑ A:M4,((Tp A).card:R):=(by exact_mod_cast b6);have b2:=sum_le_sum (s:=(univ:Finset M4)) fun D _=>b0 D;dsimp only[Ms] at a3 hsum1 a9;exact_mod_cast (by linarith only [a3,hsum1,a9,c9,b2,b7,a6,hBudget]:(T.card:R)<=(nbrSet σ T).card)
def S3:ℕ:=1000000000
def Jx:ℕ:=10000000000
def _l:ℕ:=6931471803
def _e:ℕ:=6931471808
def cdiv (a b:ℕ):ℕ:=(a+b - 1)/b
lemma cdiv_ge {a b:ℕ} (hb:0 < b):(a:ℝ)/b ≤ (cdiv a b:ℝ):=by
 rw[div_le_iff₀ (by exact_mod_cast hb)];have:a+b - 1 < ((a+b - 1)/b)*b+b:=by rw[← succ_mul];exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb
 exact_mod_cast (show a<=cdiv a b*b by dsimp[cdiv];omega)
lemma _m {a d:ℕ} (hd:0 < d):(a:ℝ)/d<=(cdiv (a*S3) d:ℝ)/S3:=by
 have hS3:(0:R) < S3:=(by norm_num[S3]);have a3:(0:R) < d:=(by exact_mod_cast hd);have h1:=(div_le_iff₀ a3).mp (cdiv_ge (a:=a*S3) hd);rw[div_le_div_iff₀ a3 hS3];push_cast at h1;linarith
lemma Qe {w_num b c:ℕ} {X:ℝ} (hX:0<=X) (hle:w_num*100000+b<=c):(w_num:ℝ)/10000*X<=((c:ℝ)/S3 - (b:ℝ)/S3)*X:=by
 have hS3:(0:R) < S3:=(by norm_num[S3]);have hr:((w_num*100000+b:ℕ):R)/S3<=(c:R)/S3:=dr (cl hle) hS3.le;have hw:(w_num:R)/10000=((w_num:R)*100000)/S3:=(by norm_num[S3];ring);push_cast at hr;rw[add_div] at hr;exact V (by linarith) hX
lemma G4 (M K:ℕ) (P:ℕ->Prop) [DecidablePred P] (hP:∀ p,¬ P p->p<=K):(pL M).card<=((Icc 1 M).filter fun p=>p.Prime/\P p).card+(pL K).card:=by
 have hu:pL M⊆(Icc 1 M).filter (fun p=>p.Prime/\P p)∪pL K:=fun p hp=>by rcases mem_primesLE.mp hp with ⟨a3,hpr⟩;by_cases h:P p;exact mem_union_left _ (l.mpr ⟨ag.mpr ⟨hpr.pos,a3⟩,hpr,h⟩);exact mem_union_right _ (mem_primesLE.mpr ⟨hP p h,hpr⟩)
 exact (C hu).trans (card_union_le _ _)
lemma Gw (s:ℕ):(pL s).card<=s/2+1:=by
 have hsub:pL s⊆insert 2 ((Icc 1 (s/2)).image (2*·+1)):=fun p hp=>by rcases mem_primesLE.mp hp with ⟨hps,hpr⟩;by_cases hp2:p=2;exact hp2 ▸ mem_insert_self _ _;have:=hpr.two_le;have:=hpr.eq_two_or_odd.resolve_left hp2;exact mem_insert_of_mem (aH.mpr ⟨(p - 1)/2,ag.mpr ⟨by omega,by omega⟩,by omega⟩)
 refine (C hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1));simp[card_Icc]
lemma Jk {x k:ℕ} (hx:0 < x) (h:x ^ 8<=2 ^ k):log (x:ℝ)<=((k:ℝ)/8)*((_e:ℝ)/Jx):=by
 have h8:8*log (x:R)<=(k:R)*log 2:=(by rw[show (8:R)=((8:ℕ):R) by norm_num,← log_pow];exact (log_le_log (pow_pos (by exact_mod_cast hx) 8) (by exact_mod_cast h)).trans_eq (log_pow _ _));have a3:log 2 < (_e:R)/Jx:=(by have:=log_two_lt_d9;norm_num[_e,Jx] at *;linarith);linarith [z a3.le (cn k)]
lemma Q0 {x k:ℕ} (h:2 ^ k<=x ^ 8):((k:ℝ)/8)*((_l:ℝ)/Jx)<=log (x:ℝ):=by
 have: 0 < x:=by
  by_contra h0;obtain rfl:x=0:=by omega
  have:=Nat.one_le_two_pow (n:=k);rw[zero_pow (by norm_num)] at h;omega
 have h8:(k:R)*log 2<=8*log (x:R):=(by rw[show (8:R)=((8:ℕ):R) by norm_num,← log_pow,← log_pow];exact log_le_log (by positivity) (by exact_mod_cast h));have a3:(_l:R)/Jx < log 2:=(by have:=log_two_gt_d9;norm_num[_l,Jx] at *;linarith);linarith [z a3.le (cn k)]
lemma Jt {a x:ℕ} (ha:2<=a) (a5:a<=x):((x:ℝ)+1) ^ a<=((a:ℝ)+1) ^ x:=by
 induction x,a5 using Nat.le_induction with
 | base=>exact le_rfl
 | succ x hle ih =>
  have hx1:(0:R) < x+1:=(by positivity);have a3:(((x:R)+2)/(x+1)) ^ a<=(exp (1/(x+1))) ^ a:=pow_le_pow_left₀ (by positivity) (by rw[show ((x:R)+2)/(x+1)=1/(x+1)+1 by field_simp;ring];exact Real.add_one_le_exp _) a;rw[← exp_nat_mul] at a3;have hax':(a:R)*(1/(x+1))<=1:=(by rw[mul_one_div,div_le_one hx1];exact_mod_cast (by omega:a<=x+1));have a4:=exp_le_exp.mpr hax';have a6:exp 1<=(a:R)+1:=(by linarith [exp_one_lt_d9,show (2:R)<=a by exact_mod_cast ha]);have hmul:(((x:R)+1)+1) ^ a=(((x:R)+2)/(x+1)) ^ a*((x:R)+1) ^ a:=(by rw[div_pow,show ((x:R)+1)+1=x+2 by ring,div_mul_cancel₀ _ (pow_ne_zero a hx1.ne')]);push_cast;rw[hmul,pow_succ'];exact (V (a3.trans (a4.trans a6)) (pow_nonneg hx1.le a)).trans (z ih (by positivity))
lemma Ku {a x:ℕ} (ha:2<=a) (a3:a<=x):log ((x:ℝ)+1)/(x:ℝ)<=log ((a:ℝ)+1)/(a:ℝ):=by
 have: (a:R)*log ((x:R)+1)<=(x:R)*log ((a:R)+1):=by
  calc (a:R)*log ((x:R)+1)=log (((x:R)+1) ^ a):=(log_pow _ _).symm
   _<=log (((a:R)+1) ^ x):=log_le_log (by positivity) (Jt ha a3)
   _=(x:R)*log ((a:R)+1):=log_pow _ _
 rw[div_le_div_iff₀ (cp (by omega)) (cp (by omega))];linarith
private lemma eq_nat_sqrt {x s:ℕ} (h1:s*s ≤ x) (h2:x < (s+1)*(s+1)):s=Nat.sqrt x:=
 Nat.eq_sqrt.mpr ⟨h1,h2⟩
def Qz (q:ℕ):ℕ:=((2 ^ (q/4)) ^ 4)*(2 ^ (q % 4))
lemma Wb (q:ℕ):Qz q=2 ^ q:=by dsimp[Qz];rw[← pow_mul,← pow_add,mul_comm (q/4) 4,div_add_mod]
def checkPrimeBounds (N_lo sq_lo sq8_lo N_hi w_num q_ub q_lo p_lb q_N_ub q_N_lo1:ℕ):Bool:=
 let half_lo:=N_lo/2
 let num_pi_lb:=_l - cdiv (q_lo*_e) (8*half_lo)
 let den_pi_ub:=cdiv (q_ub*_e) 8
 let pi_frac_lb:=(num_pi_lb*S3)/den_pi_ub
 let sqrt_sub:=cdiv S3 sq_lo+cdiv (2*S3) (N_lo - 1)+cdiv S3 (2*sq_lo*half_lo)
 let num_N_lb:=2*_l - cdiv (2*q_N_lo1*_e) (8*N_lo)
 let den_N_ub:=cdiv (q_N_ub*_e) 8
 let pi_N_frac:=(num_N_lb*S3)/den_N_ub
 let den_buf:=(p_lb*_l)/8
 let buf_ub:=cdiv (2*_e*S3) (8*den_buf)+cdiv S3 sq8_lo
 let buf_need:=cdiv (2*S3) sq_lo+cdiv (8*S3) (N_lo - 1)
 decide (
  25000 ≤ N_lo ∧ N_lo ≤ N_hi ∧
  sq_lo*sq_lo ≤ N_lo ∧ N_lo < (sq_lo+1)*(sq_lo+1) ∧
  sq8_lo*sq8_lo ≤ 8*N_lo ∧ 8*N_lo < (sq8_lo+1)*(sq8_lo+1) ∧
  (N_hi/2) ^ 8 ≤ Qz q_ub ∧ (N_lo/2+1) ^ 8 ≤ Qz q_lo ∧
  Qz p_lb ≤ (N_lo/32) ^ 8 ∧ 0 < p_lb ∧
  N_hi ^ 8 ≤ Qz q_N_ub ∧ (N_lo+1) ^ 8 ≤ Qz q_N_lo1 ∧
  cdiv (q_lo*_e) (8*half_lo) ≤ _l ∧ 0 < den_pi_ub ∧
  sqrt_sub ≤ pi_frac_lb ∧ w_num*100000 ≤ pi_frac_lb - sqrt_sub ∧
  cdiv (2*q_N_lo1*_e) (8*N_lo) ≤ 2*_l ∧ 0 < den_N_ub ∧ 0 < den_buf ∧
  buf_ub ≤ pi_N_frac ∧ w_num*100000 ≤ pi_N_frac - buf_ub ∧
  buf_ub ≤ pi_frac_lb ∧ buf_need ≤ pi_frac_lb - buf_ub ∧ buf_ub ≤ S3 ∧
  65 ≤ (w_num*half_lo)/10000 ∧ w_num ≤ 1999 ∧ 50000 ≤ w_num*sq_lo)
lemma G2 {a3 M b7 q_ub q_lo k2:ℕ} (c6:0 < k2) (c7:2<=a3) (hlo:a3<=M) (hhi:M<=b7) (c3:b7 ^ 8<=2 ^ q_ub) (b8:(a3+1) ^ 8<=2 ^ q_lo) (hc:cdiv (k2*q_lo*_e) (8*a3)<=k2*_l) (hd:0 < cdiv (q_ub*_e) 8):(((k2*_l - cdiv (k2*q_lo*_e) (8*a3))*S3/cdiv (q_ub*_e) 8:ℕ):ℝ)/S3*((M:ℝ)/k2)<=((pL M).card:ℝ):=by
 have b3:(0:R) < Jx:=(by norm_num[Jx]);have hS3:(0:R) < S3:=(by norm_num[S3]);have a8:(0:R) < k2:=(by exact_mod_cast c6);have c5:=Chebyshev.pi_ge M;rw[← primesLE_card_eq_primeCounting] at c5;have b0:0 < log (M:R):=log_pos (by exact_mod_cast (by omega:1 < M));have b2:=Jk (by omega:0 < M) ((Nat.pow_le_pow_left hhi 8).trans c3);have a6:=Jk (by omega:0 < a3+1) b8
 have b9:(k2:R)*log ((M:R)+1)/M<=((k2*q_lo:R)*_e/Jx)/(8*a3):=by
  have h1:=Ku c7 hlo;push_cast at h1 a6;exact (by ring:(k2:R)*log ((M:R)+1)/M=k2*(log ((M:R)+1)/M)) ▸
   ((z h1 a8.le).trans (z (dr a6 (by positivity)) a8.le)).trans_eq (by ring)
 let a5:=k2*_l - cdiv (k2*q_lo*_e) (8*a3);let a9:=cdiv (q_ub*_e) 8;have b1:log (M:R)<=(a9:R)/Jx:=b2.trans
  ((show ((q_ub:R)/8)*(_e/Jx)=((q_ub*_e:ℕ):R)/8/Jx by push_cast;ring) ▸
   dr (cdiv_ge (by norm_num)) b3.le)
 have a4:(a5:R)/Jx<=k2*log 2 - k2*log ((M:R)+1)/M:=by
  have c8:(_l:R)/Jx < log 2:=by have:=log_two_gt_d9;norm_num[_l,Jx] at *;linarith
  have hc':(k2:R)*log ((M:R)+1)/M<=(cdiv (k2*q_lo*_e) (8*a3):R)/Jx:=
   b9.trans ((show ((k2*q_lo:R)*_e/Jx)/(8*a3)=((k2*q_lo*_e:ℕ):R)/((8*a3:ℕ):R)/Jx by push_cast;ring) ▸
    dr (cdiv_ge (by omega)) b3.le)
  have hmul:=z c8.le a8.le;dsimp[a5];rw[cast_sub hc,sub_div];push_cast;have:((k2:R)*_l)/Jx=k2*((_l:R)/Jx):=by ring
  linarith only [hmul,this,hc']
 have hdiv_le:((a5*S3/a9:ℕ):R)/S3<=(a5:R)/a9:=(by rw[div_le_div_iff₀ hS3 (by exact_mod_cast hd)];exact_mod_cast dml (a5*S3) a9);have b4:(a5:R)/a9<=(k2*log 2 - k2*log ((M:R)+1)/M)/log (M:R):=by rw[show (a5:R)/a9=((a5:R)/Jx)/((a9:R)/Jx) by field_simp [b3.ne']];exact div_le_div₀ (le_trans (by positivity) a4) a4 b0 b1
 have b6:((M:R)*log 2 - log ((M:R)+1))/log (M:R) =
  (k2*log 2 - k2*log ((M:R)+1)/M)/log (M:R)*((M:R)/k2):=by
  field_simp [show (M:R)≠0 by exact_mod_cast (by omega:0 < M).ne',a8.ne']
 linarith only [c5,b6,V (hdiv_le.trans b4) (af (cn M) a8.le)]
lemma K9 {N_lo N p_lb:ℕ} (hNlo:32 < N_lo) (hlo:N_lo<=N) (b4:2 ^ p_lb<=(N_lo/32) ^ 8) (a9:0 < p_lb*_l/8):((pL (N/32)).card:ℝ)<=((cdiv (2*_e*S3) (8*(p_lb*_l/8))+cdiv S3 ((8*N_lo).sqrt):ℕ):ℝ)/S3*((N:ℝ)/2):=by
 have a5:(0:R) < Jx:=(by norm_num[Jx]);have hNpos:(0:R) < N:=(by exact_mod_cast (by omega:0 < N));have c3:⌊(N:R)/32⌋₊=N/32:=Nat.floor_eq_iff (by positivity) |>.mpr
  ⟨(le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast dml N 32),
   (div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega:N < (N/32+1)*32))⟩
 have a8:=Chebyshev.pi_le_log4_mul_div (x:=(N:R)/32) ((lt_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega:32 < N)));rw[c3,← primesLE_card_eq_primeCounting] at a8;let a3:=p_lb*_l/8
 have a4:(a3:R)/Jx<=log ((N:R)/32):=
  ((dr (show (a3:R)<=((p_lb*_l:ℕ):R)/8 from by
   rw[le_div_iff₀ (by norm_num)];exact_mod_cast dml (p_lb*_l) 8) a5.le).trans_eq (by push_cast;ring)).trans
   ((Q0 b4).trans (log_le_log (by exact_mod_cast (by omega:0 < N_lo/32))
    ((le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (dml N_lo 32).trans hlo))))
 have hsp:0 < sr ((N:R)/32):=sqrt_pos.mpr (by linarith only [hNpos]);have a6:0 < (a3:R)/Jx:=(by exact_mod_cast div_pos (by exact_mod_cast a9) a5);have b1:log ((N:R)/32)=2*log (sr ((N:R)/32)):=(by rw[Real.log_sqrt (by positivity)];ring);have b0:0 < log (sr ((N:R)/32)):=(by linarith only [a4,a6,b1]);have b7:log 2<=(_e:R)/Jx:=by have:=log_two_lt_d9;norm_num[_e,Jx] at *;linarith
 have b3:log 4*((N:R)/32)/log (sr ((N:R)/32)) <=
  ((cdiv (2*_e*S3) (8*a3):ℕ):R)/S3*((N:R)/2):=by
  have heq:log 4*((N:R)/32)/log (sr ((N:R)/32))=((2*log 2)/(8*log ((N:R)/32)))*((N:R)/2):=(by rw[show (4:R)=(2:R) ^ (2:ℕ) by norm_num,log_pow,b1];norm_num;field_simp [b0.ne'];ring);have b9:=div_le_div₀ (by positivity) (by linarith only [b7]:2*log 2<=2*((_e:R)/Jx))
   (by linarith only [a6]) (by linarith only [a4]:8*((a3:R)/Jx)<=8*log ((N:R)/32))
  rw[heq];refine V (b9.trans ((by push_cast;field_simp [a5.ne']:
   (2*((_e:R)/Jx))/(8*((a3:R)/Jx))=((2*_e:ℕ):R)/((8*a3:ℕ):R)) ▸ ?_)) (by linarith only [hNpos])
  simpa [Nat.mul_assoc] using _m (a:=2*_e) (d:=8*a3) (by omega)
 have b8:sr ((N:R)/32)<=((cdiv S3 ((8*N_lo).sqrt):ℕ):R)/S3*((N:R)/2):=by
  have b2:0 < (8*N_lo).sqrt:=sqrt_pos.mpr (by omega);have hsqr:(0:R) < (8*N_lo).sqrt:=by exact_mod_cast b2
  have b6:((8*N_lo).sqrt:R)*sr ((N:R)/32)<=(N:R)/2:=by
   rw[← Real.sqrt_sq hsqr.le,← Real.sqrt_mul (by positivity)];refine (sqrt_le_sqrt ?_).trans_eq (sqrt_sq (by positivity));have:((8*N_lo).sqrt:R)*(8*N_lo).sqrt<=8*N:=by exact_mod_cast (sqrt_le (8*N_lo)).trans (by omega)
   nlinarith only [this,hNpos]
  exact ((le_div_iff₀ hsqr).mpr (by linarith only [b6]) |>.trans_eq (one_div_mul_eq_div _ _).symm).trans
   (V (by simpa using _m (a:=1) b2) (by linarith only [hNpos]))
 push_cast;rw[add_div,add_mul];linarith only [a8,b3,b8]
lemma Ja {a b d1 d2:ℕ} (hd1:0 < d1) (hd2:0 < d2) {X:R} (hX:0<=X):((a:R)/d1+(b:R)/d2)*X<=((cdiv (a*S3) d1+cdiv (b*S3) d2:ℕ):R)/S3*X:=by
 have h1:=_m (a:=a) hd1;have h2:=_m (a:=b) hd2;exact V (by push_cast;rw[add_div];linarith only [h1,h2]) hX
lemma Q1 {S:Finset ℕ} {N:ℕ} {P:ℕ->Prop} [DecidablePred P] (h:S=((Icc 1 (N/2)).filter fun p=>p.Prime/\P p).image (2*·)):S.card=((Icc 1 (N/2)).filter fun p=>p.Prime/\P p).card:=
 h ▸ card_image_of_injective _ fun _ _ h=>by omega
lemma Qf (w_num N:ℕ):(((w_num*(N/2))/10000:ℕ):ℝ)<=(w_num:ℝ)/10000*((N/2:ℕ):ℝ):=by
 calc (((w_num*(N/2))/10000:ℕ):R)<=((w_num*(N/2):ℕ):R)/10000:=
  (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast dml _ _)
  _=_:=by push_cast;ring
lemma Q2 {N_lo N_hi w_num q_ub q_lo N:ℕ} (c5:25000<=N_lo) (hlo:N_lo<=N) (hhi:N<=N_hi) (b2:(N_hi/2) ^ 8<=2 ^ q_ub) (a9:(N_lo/2+1) ^ 8<=2 ^ q_lo) (b0:cdiv (q_lo*_e) (8*(N_lo/2))<=_l) (b1:0 < cdiv (q_ub*_e) 8) (b7:w_num*100000+(cdiv S3 (N_lo.sqrt)+cdiv (2*S3) (N_lo - 1)+cdiv S3 (2*N_lo.sqrt*(N_lo/2)))<=(_l - cdiv (q_lo*_e) (8*(N_lo/2)))*S3/cdiv (q_ub*_e) 8):(w_num*(N/2))/10000<=(Ew N).card:=by
 set W:=(w_num*(N/2))/10000;have a5:0 < N_lo.sqrt:=sqrt_pos.mpr (by omega);have b9:=Qf w_num N;have c6:=Q1 (S:=Ew N) rfl
 have a6:((pL (N/2)).card:R)<=(Ew N).card+((N.sqrt/2+1:ℕ):R):=by
  have:=G4 (N/2) (N.sqrt) (N.sqrt < ·) fun _ h=>by omega
  have:=Gw (N.sqrt);exact_mod_cast (by omega:(pL (N/2)).card<=(Ew N).card+(N.sqrt/2+1))
 have b3:=G2 (k2:=1) (by norm_num) (by omega:2<=N_lo/2) (div_le_div_right hlo) (div_le_div_right hhi)
  b2 a9 (by simpa using b0) b1
 simp only[Nat.one_mul,cast_one,div_one] at b3;let a3:=2*N_lo.sqrt*(N_lo/2);let b6:=cdiv S3 (N_lo.sqrt)+cdiv (2*S3) (N_lo - 1)+cdiv S3 a3;let M:R:=(N/2:ℕ)
 have a4:((N.sqrt/2+1:ℕ):R)<=(b6:R)/S3*M:=by
  have c3:N_lo.sqrt*N.sqrt<=N:=(mul_le_mul_right _ (Nat.sqrt_le_sqrt hlo)).trans (sqrt_le N);have b8:((N.sqrt/2:ℕ):R)<=(N.sqrt:R)/2:=(le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast dml _ 2);have hsqr:(0:R) < N_lo.sqrt:=(by exact_mod_cast a5);have b4:(0:R) < ((N_lo - 1:ℕ):R):=by exact_mod_cast (by omega:0 < N_lo - 1)
  have ht1:(N.sqrt:R)/2<=M/N_lo.sqrt+1/(2*N_lo.sqrt):=by
   have:(N_lo.sqrt:R)*N.sqrt<=2*M+1:=by dsimp only[M];exact_mod_cast (by omega:N_lo.sqrt*N.sqrt<=2*(N/2)+1)
   rw[show M/N_lo.sqrt+1/(2*N_lo.sqrt)=(2*M+1)/(2*N_lo.sqrt) by field_simp [hsqr.ne'],
    div_le_div_iff₀ (by norm_num) (by positivity)];linarith only [this]
  have ht2:(1:R)<=2*M/((N_lo - 1:ℕ):R):=(by rw[le_div_iff₀ b4,one_mul];dsimp only[M];exact_mod_cast (by omega:N_lo - 1<=2*(N/2)));have ht3:1/(2*(N_lo.sqrt:R))<=M/a3:=by have h1:(1:R)<=M/((N_lo/2:ℕ):R):=(one_le_div (by exact_mod_cast (by omega:0 < N_lo/2))).mpr (by dsimp only[M];exact_mod_cast div_le_div_right hlo);exact (dr h1 (by positivity)).trans_eq (by dsimp[a3,M];push_cast;ring)
  have hd12:=Ja (a:=1) (b:=2) a5 (by omega:0 < N_lo - 1) (cn _:0<=M);have a8:=V (_m (a:=1) (d:=a3) (Nat.mul_pos (Nat.mul_pos (by decide) a5) (Nat.div_pos (by omega:2<=N_lo) (by decide)))) (cn _:0<=M);simp only[Nat.one_mul,cast_one] at a8
  have hcomb:((N.sqrt/2+1:ℕ):R)<=((1:R)/N_lo.sqrt+2/((N_lo - 1:ℕ):R))*M+(1:R)/a3*M:=by
   have:((1:R)/N_lo.sqrt+2/((N_lo - 1:ℕ):R))*M+(1:R)/a3*M =
    M/N_lo.sqrt+2*M/((N_lo - 1:ℕ):R)+M/a3:=by ring
   push_cast;linarith only [b8,ht1,ht2,ht3,this]
  dsimp[b6];simp only[Nat.one_mul,cast_one,Nat.cast_ofNat] at hd12
  rw[show ((cdiv S3 (N_lo.sqrt)+cdiv (2*S3) (N_lo - 1)+cdiv S3 a3:ℕ):R)/S3*M =
   ((cdiv S3 (N_lo.sqrt)+cdiv (2*S3) (N_lo - 1):ℕ):R)/S3*M+(cdiv S3 a3:R)/S3*M by push_cast;ring]
  exact hcomb.trans (add_le_add hd12 a8)
 exact_mod_cast (by linarith only [b9,Qe (cn _:0<=M) b7,b3,a4,a6]:(W:R)<=(Ew N).card)
lemma Q3 {N_lo N_hi w_num p_lb q_N_ub q_N_lo1 N:ℕ} (b6:25000<=N_lo) (hlo:N_lo<=N) (hhi:N<=N_hi) (a9:2 ^ p_lb<=(N_lo/32) ^ 8) (_hp_pos:0 < p_lb) (a4:N_hi ^ 8<=2 ^ q_N_ub) (a3:(N_lo+1) ^ 8<=2 ^ q_N_lo1) (b1:cdiv (2*q_N_lo1*_e) (8*N_lo)<=2*_l) (b2:0 < cdiv (q_N_ub*_e) 8) (a6:0 < p_lb*_l/8) (b3:w_num*100000+(cdiv (2*_e*S3) (8*(p_lb*_l/8))+cdiv S3 ((8*N_lo).sqrt))<=(2*_l - cdiv (2*q_N_lo1*_e) (8*N_lo))*S3/cdiv (q_N_ub*_e) 8):(w_num*(N/2))/10000<=(Ow N).card:=by
 set W:=(w_num*(N/2))/10000;have b4:(W:R)<=(w_num:R)/10000*((N:R)/2):=(Qf w_num N).trans (z ((le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast dml N 2)) (by positivity))
 have a5:((pL N).card:R)<=(Ow N).card+((pL (N/32)).card:R):=by
  exact_mod_cast G4 N (N/32) (N < 32*·) fun _ h=>by omega
 have a8:=G2 (k2:=2) (by norm_num) (by omega) hlo hhi a4 a3 b1 b2;simp only[Nat.cast_ofNat] at a8;have b0:=K9 (by omega:32 < N_lo) hlo a9 a6;exact_mod_cast (by linarith only [b4,Qe (by positivity:(0:R)<=(N:R)/2) b3,a8,b0,a5]:(W:R)<=(Ow N).card)
lemma Jb {N_lo m n:ℕ} (hmn:m<=n) (hlo:N_lo<=m*n):N_lo.sqrt*m<=m*n:=by
 by_contra! h;have:n < N_lo.sqrt:=by nlinarith
 nlinarith [(sqrt_le N_lo).trans hlo,Nat.mul_le_mul_left m hmn]
lemma Ka {N_lo N_hi q_ub q_lo p_lb m n:ℕ} (_hm:3<=m) (hmn:m<=n) (c7:25000<=N_lo) (hlo:N_lo<=m*n) (hhi:m*n<=N_hi) (b8:(N_hi/2) ^ 8<=2 ^ q_ub) (b1:(N_lo/2+1) ^ 8<=2 ^ q_lo) (b4:2 ^ p_lb<=(N_lo/32) ^ 8) (b2:cdiv (q_lo*_e) (8*(N_lo/2))<=_l) (b3:0 < cdiv (q_ub*_e) 8) (a5:0 < p_lb*_l/8) (a6:cdiv (2*_e*S3) (8*(p_lb*_l/8))+cdiv S3 ((8*N_lo).sqrt)<=S3) (c5:cdiv (2*S3) (N_lo.sqrt)+cdiv (8*S3) (N_lo - 1)+(cdiv (2*_e*S3) (8*(p_lb*_l/8))+cdiv S3 ((8*N_lo).sqrt))<=(_l - cdiv (q_lo*_e) (8*(N_lo/2)))*S3/cdiv (q_ub*_e) 8):m+3<=(Ewh (m*n)).card:=by
 set N:=m*n;have hS3:(0:R) < S3:=(by norm_num[S3]);have b0:0 < N_lo.sqrt:=sqrt_pos.mpr (by omega);have c8:=Q1 (S:=Ewh N) rfl
 have a9:((pL (N/2)).card:R)<=(Ewh N).card+((pL (N/32)).card:R):=by
  have:=G4 (N/2) (N/32) (N < 32*·) fun _ h=>by omega
  exact_mod_cast (by omega:(pL (N/2)).card<=(Ewh N).card+(pL (N/32)).card)
 have b9:=G2 (k2:=1) (by norm_num) (by omega:2<=N_lo/2) (div_le_div_right hlo) (div_le_div_right hhi)
  b8 b1 (by simpa using b2) b3
 simp only[Nat.one_mul,cast_one,div_one] at b9;let a8:=cdiv (2*_e*S3) (8*(p_lb*_l/8))+cdiv S3 ((8*N_lo).sqrt);let M:R:=(N/2:ℕ);have a3:((pL (N/32)).card:R)<=(a8:R)/S3*M+1/2:=by have c6:(N:R)/2<=M+1/2:=(by linarith only [show (N:R)<=2*M+1 by dsimp only[M];exact_mod_cast (by omega:N<=2*(N/2)+1)]);have b6:(a8:R)/S3<=1:=(div_le_one hS3).mpr (by exact_mod_cast a6);linarith only [K9 (by omega:32 < N_lo) hlo b4 a5,z c6 (af (cn a8) hS3.le),b6]
 have b7:N_lo.sqrt*m<=N:=Jb hmn hlo
 have a4:(m:R)+3+1/2<=((cdiv (2*S3) (N_lo.sqrt)+cdiv (8*S3) (N_lo - 1):ℕ):R)/S3*M:=by
  have hsqr:(0:R) < N_lo.sqrt:=by exact_mod_cast b0
  have ht1:(m:R)<=2*M/N_lo.sqrt+1/N_lo.sqrt:=by
   have:(N_lo.sqrt:R)*m<=2*M+1:=by dsimp only[M];exact_mod_cast b7.trans (by omega)
   rw[← add_div,le_div_iff₀ hsqr];linarith only [this]
  have ht2:(4:R)<=8*M/((N_lo - 1:ℕ):R):=(le_div_iff₀ (by exact_mod_cast (by omega:0 < N_lo - 1))).mpr (by dsimp only[M];exact_mod_cast (by omega:4*(N_lo - 1)<=8*(N/2)));have c3:(1:R)/N_lo.sqrt<=1/2:=b5 (by norm_num) (by exact_mod_cast le_sqrt.mpr (by omega:4<=N_lo));have hc:=Ja (a:=2) (b:=8) b0 (by omega:0 < N_lo - 1) (cn _:0<=M);simp only[Nat.cast_ofNat] at hc
  linarith only [ht1,ht2,c3,hc,show ((2:R)/N_lo.sqrt+8/((N_lo - 1:ℕ):R))*M =
   2*M/N_lo.sqrt+8*M/((N_lo - 1:ℕ):R) by ring]
 have hr:=dr (by exact_mod_cast c5:
  ((cdiv (2*S3) (N_lo.sqrt)+cdiv (8*S3) (N_lo - 1)+a8:ℕ):R) <=
   (((_l - cdiv (q_lo*_e) (8*(N_lo/2)))*S3/cdiv (q_ub*_e) 8:ℕ):R)) hS3.le
 rw[cast_add,add_div] at hr
 exact_mod_cast (by linarith only [a9,b9,a3,a4,V hr (cn _:0<=M)]:
  (m:R)+3<=(Ewh N).card)
lemma prime_bounds_sound {N_lo sq_lo sq8_lo N_hi w_num q_ub q_lo p_lb q_N_ub q_N_lo1 m n:ℕ}
 (hm:3 ≤ m) (hmn:m ≤ n) (hlo:N_lo ≤ m*n) (hhi:m*n ≤ N_hi)
 (hchk:checkPrimeBounds N_lo sq_lo sq8_lo N_hi w_num q_ub q_lo p_lb q_N_ub q_N_lo1=true):
 let N:=m*n
 let W:=(w_num*(N/2))/10000
 25000 ≤ N ∧ 65 ≤ W ∧ m+2 ≤ W ∧ 10*W ≤ N ∧ W ≤ (E_wild4 N).card ∧ W ≤ (O_wild4 N).card ∧ m+3 ≤ (E_wild4_hi N).card:=by
 dsimp only[checkPrimeBounds] at hchk;simp only[decide_eq_true_eq] at hchk
 rcases hchk with ⟨c6,_,d3,d0,b8,b6,a6,a4,a5,b3,a9,a3,
  b1,b2,b7,d6,c7,c8,a8,b9,d5,b4,c3,c5,hW65,hw1999,c9⟩
 rw[Wb] at a6 a4 a5 a9 a3;have h1:=eq_nat_sqrt d3 d0;have h2:=eq_nat_sqrt b8 b6;subst h1 h2;set N:=m*n;set W:=(w_num*(N/2))/10000;have b0:N_lo.sqrt*m<=N:=Jb hmn hlo;have hm2:m+2<=W:=by have h1:50000*m<=w_num*N:=(mul_le_mul_right m c9).trans (by rw[mul_assoc];exact Nat.mul_le_mul_left w_num b0);exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by rw[mul_comm];nlinarith only [h1,show N<=2*(N/2)+1 by omega,hw1999,hm])
 have d4:10*W<=N:=by have hdiv:W*10000<=w_num*(N/2):=dml _ _;have: w_num*(N/2)<=1999*(N/2):=Nat.mul_le_mul_right _ hw1999;omega
 exact ⟨by omega,hW65.trans (div_le_div_right (mul_le_mul_left _ (div_le_div_right hlo))),hm2,d4,
  Q2 c6 hlo hhi a6 a4 b1 b2 (Nat.add_le_of_le_sub b7 d6),
  Q3 c6 hlo hhi a5 b3 a9 a3 c7 c8 a8 (Nat.add_le_of_le_sub b9 d5),
  Ka hm hmn c6 hlo hhi a6 a4 a5 b1 b2 a8 c5 (Nat.add_le_of_le_sub b4 c3)⟩
def Gr (n d a3:ℕ):Bool:=
 match a3 with | 0=>false | a3+1=>if d*d > n then true else if n % d=0 then false else Gr n (d+1) a3
def Q4 (n:ℕ):Bool:=2<=n && Gr n 2 n
lemma Kf {n d a3:ℕ} (h:Gr n d a3=true) (a4:∀ k,2<=k->k < d->¬ k∣n) (hn:2<=n):n.Prime:=by
 induction a3 generalizing d with
 | zero=>simp[Gr] at h
 | succ f ih =>
  dsimp[Gr] at h;split_ifs at h with hsq hmod
  . by_contra hnpr;have h2:=(Nat.minFac_prime (n:=n) (by omega)).two_le;have hlt:¬ n.minFac < d:=fun h'=>a4 _ h2 h' (Nat.minFac_dvd n);have a5:n.minFac*n.minFac<=n:=(by simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnpr);nlinarith only [hsq,hlt,a5]
  . exact ih h (fun k a6 a8 hd=>by by_cases he:k=d;subst he;exact hmod (Nat.mod_eq_zero_of_dvd hd);exact a4 k a6 (by omega) hd)
lemma Q5 {n:ℕ} (h:Q4 n=true):n.Prime:=by
 simp only[Q4,Bool.and_eq_true,decide_eq_true_eq] at h;exact Kf h.2 (fun _ _ _=>by omega) h.1
def Js:List ℕ->Bool
 | []=>true | [_]=>true | a :: b :: t=>decide (a < b) && Js (b :: t)
lemma Gs:∀ l:List ℕ,Js l=true->l.Pairwise (· < ·)
 | [],_=>.nil | [_],_=>List.pairwise_singleton _ _
 | a :: b :: t,h=>by
  simp only[Js,Bool.and_eq_true,decide_eq_true_eq] at h
  have ih:=Gs (b :: t) h.2
  refine .cons (fun c hc=>?_) ih
  rcases mem_cons.mp hc with rfl | hct;exact h.1;exact h.1.trans ((pwc.mp ih).1 c hct)
def qs1000:List ℕ:=
 [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
  97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,
  197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,
  313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,
  439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,
  571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,
  691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,
  829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,
  977,983,991,997]
abbrev qsF:=qs1000.toFinset
private noncomputable def Qk_box : PLift (qs1000.all (fun q=>Q4 q && decide (11<=q/\q<=997))=true) := ⟨by decide +kernel⟩
lemma Qk:qs1000.all (fun q=>Q4 q && decide (11<=q/\q<=997))=true:=Qk_box.down
private noncomputable def Qc_box : PLift (Js qs1000=true) := ⟨by decide +kernel⟩
lemma Qc:Js qs1000=true:=Qc_box.down
lemma qs1000_primes:∀ q∈qs1000,Nat.Prime q ∧ 11 ≤ q ∧ q ≤ 997:=fun q hq=>by
 have ha:=List.all_eq_true.mp Qk q hq;simp only[Bool.and_eq_true,decide_eq_true_eq] at ha;exact ⟨Q5 ha.1,ha.2⟩
lemma _9:qs1000.Pairwise (· < ·):=Gs qs1000 Qc
lemma Qm:qs1000.Nodup:=_9.imp fun h=>ne_of_lt h
def _d:ℕ:=1000000000000000000
def mScale:ℕ:=1000000000000
structure V9 where
 v0:ℕ
 v1:ℕ
 v2:ℕ
 v3:ℕ
 v4:ℕ
 v5:ℕ
 v6:ℕ
 v7:ℕ
 v8:ℕ
def V9.get (a:V9):ℕ->ℕ
 | 0=>a.v0 | 1=>a.v1 | 2=>a.v2 | 3=>a.v3 | 4=>a.v4
 | 5=>a.v5 | 6=>a.v6 | 7=>a.v7 | 8=>a.v8 | _=>0
def V9.add (a b:V9):V9:=
 ⟨a.v0+b.v0,a.v1+b.v1,a.v2+b.v2,a.v3+b.v3,a.v4+b.v4,a.v5+b.v5,a.v6+b.v6,a.v7+b.v7,a.v8+b.v8⟩
lemma V9.add_get (a b:V9) (m:ℕ):(a.add b).get m=a.get m+b.get m:=by rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
def J7 (a:V9) (d1 d2 d3 d4 d5 d6 d7 d8:ℕ):V9:=
 ⟨0,cdiv a.v0 d1,cdiv (2*a.v1) d1+cdiv a.v0 d2,
  cdiv (3*a.v2) d1+cdiv (3*a.v1) d2+cdiv a.v0 d3,
  cdiv (4*a.v3) d1+cdiv (6*a.v2) d2+cdiv (4*a.v1) d3+cdiv a.v0 d4,
  cdiv (5*a.v4) d1+cdiv (10*a.v3) d2+cdiv (10*a.v2) d3+cdiv (5*a.v1) d4+cdiv a.v0 d5,
  cdiv (6*a.v5) d1+cdiv (15*a.v4) d2+cdiv (20*a.v3) d3+cdiv (15*a.v2) d4+cdiv (6*a.v1) d5+cdiv a.v0 d6,
  cdiv (7*a.v6) d1+cdiv (21*a.v5) d2+cdiv (35*a.v4) d3+cdiv (35*a.v3) d4+cdiv (21*a.v2) d5+cdiv (7*a.v1) d6+cdiv a.v0 d7,
  cdiv (8*a.v7) d1+cdiv (28*a.v6) d2+cdiv (56*a.v5) d3+cdiv (70*a.v4) d4+cdiv (56*a.v3) d5+cdiv (28*a.v2) d6+cdiv (8*a.v1) d7+cdiv a.v0 d8⟩
lemma W0 (a:V9) (d:ℕ->ℕ) {m:ℕ} (hm:m<=8):(J7 a (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8)).get m=∑ j∈Icc 1 m,cdiv (m.choose j*a.get (m - j)) (d j):=by
 have hi:∀ k,Icc 1 (k+1)=insert (k+1) (Icc 1 k):=fun k=>by ext x;simp[mem_Icc];omega
 interval_cases m <;> simp[J7,V9.get,hi,Nat.choose,mul_comm] <;> ring
structure DPState where
 l0:V9
 l1:V9
 l2:V9
 l3:V9
 c0:V9
 c1:V9
 c2:V9
 h:V9
def W9:DPState:=let r0:V9:=⟨_d,0,0,0,0,0,0,0,0⟩;let rz:V9:=⟨0,0,0,0,0,0,0,0,0⟩;⟨r0,rz,rz,rz,r0,rz,rz,r0⟩
def _0 (q:ℕ):ℕ:=
 let a:=if 16*16<=q then 16 else 0
 let a:=if (a+8)*(a+8)<=q then a+8 else a
 let a:=if (a+4)*(a+4)<=q then a+4 else a
 let a:=if (a+2)*(a+2)<=q then a+2 else a
 if (a+1)*(a+1)<=q then a+1 else a
lemma W4 (q:ℕ):_0 q<=q.sqrt:=by
 refine le_sqrt.mpr ?_
 have s:∀ a s:ℕ,a*a<=q->(if (a+s)*(a+s)<=q then a+s else a)*(if (a+s)*(a+s)<=q then a+s else a)<=q:=
  fun a s ha=>by split_ifs with h <;> assumption
 dsimp only[_0];exact s _ 1 (s _ 2 (s _ 4 (s _ 8 (by split_ifs with h;exact h;omega))))
lemma W1 {q:ℕ} (hq:4<=q):0 < _0 q:=by
 dsimp only[_0];split_ifs <;> omega
def Wc (a:V9) (q:ℕ):V9:=
 let q2:=q*q;let q3:=q2*q;let q4:=q3*q;let q5:=q4*q;let q6:=q5*q;let q7:=q6*q;let q8:=q7*q;let q9:=q8*q
 J7 a q2 q3 q4 q5 q6 q7 q8 q9
def Wd (a:V9) (q:ℕ):V9:=
 let q2:=q*q;let q3:=q2*q;let q4:=q3*q;let q5:=q4*q;let q6:=q5*q;let q7:=q6*q;let q8:=q7*q
 J7 a q q2 q3 q4 q5 q6 q7 q8
def Wf (a:V9) (q:ℕ):V9:=
 let r:=_0 q;let q2:=q*q;let q3:=q2*q;let q4:=q3*q;let q5:=q4*q;let q6:=q5*q;let q7:=q6*q;let q8:=q7*q
 J7 a (r*q) (r*q2) (r*q3) (r*q4) (r*q5) (r*q6) (r*q7) (r*q8)
def K3 (q:ℕ) (st:DPState):DPState:=
 ⟨st.l0,st.l1.add (Wc st.l0 q),st.l2.add (Wc st.l1 q),(st.l3.add (Wc st.l2 q)).add (Wc st.l3 q),
  st.c0,st.c1.add (Wd st.c0 q),st.c2.add (Wd st.c1 q),st.h.add (Wf st.h q)⟩
def Gd:List ℕ->DPState | []=>W9 | q :: t=>K3 q (Gd t)
def G0:DPState:=Gd qs1000
def Kv (m:ℕ):ℕ:=cdiv (G0.l0.get m+G0.l1.get m+G0.l2.get m+G0.l3.get m) 1000000
def Qn (m:ℕ):ℕ:=cdiv (G0.l1.get m+G0.l2.get m) 1000000
def Qt (m:ℕ):ℕ:=cdiv (G0.l3.get m) 1000000
def Q6 (m:ℕ):ℕ:=cdiv (G0.c1.get m+G0.c2.get m) 1000000
def Qu (m:ℕ):ℕ:=cdiv (G0.h.get m) 1000000
noncomputable def W_Q (x:ℕ):ℝ:=∑ q∈qs1000.toFinset,if q∣x then (1:ℝ)/q else 0
def _a {ι:Type*} [Fintype ι] (S:Finset ℕ) (σ:ι->↑S):Finset ℕ:=univ.image fun i=>(σ i).val
noncomputable def Gt {ι:Type*} [Fintype ι] (S:Finset ℕ) (σ:ι->↑S):R:=∏ i:ι,(1:R)/(σ i).val
def _h {ι:Type*} [Fintype ι] (S:Finset ℕ) (σ:ι->↑S):ℕ:=∏ p∈_a S σ,p
def J3 {ι:Type*} [Fintype ι] (S:Finset ℕ) (σ:ι->↑S):ℕ:=∏ p∈_a S σ,p.sqrt
noncomputable def _b (ι:Type*) [Fintype ι] [DecidableEq ι] (P:List ℕ) (s:ℕ):R:=
 ∑ σ:ι->↑P.toFinset,if min 3 (_a P.toFinset σ).card=s then Gt P.toFinset σ/(_h P.toFinset σ:R) else 0
noncomputable def _j (ι:Type*) [Fintype ι] [DecidableEq ι] (P:List ℕ) (s:ℕ):R:=
 ∑ σ:ι->↑P.toFinset,if (_a P.toFinset σ).card=s then Gt P.toFinset σ else 0
noncomputable def _t (ι:Type*) [Fintype ι] [DecidableEq ι] (P:List ℕ):R:=
 ∑ σ:ι->↑P.toFinset,Gt P.toFinset σ/(J3 P.toFinset σ:R)
lemma _o {a:V9} {d:ℕ->ℕ} {m:ℕ} (hm:m<=8) (hd:∀ j,0 < d j) {f:ℕ->ℝ} (hf:∀ k ≤ m,f k<=(a.get k:ℝ)/_d):∑ j∈Icc 1 m,(m.choose j:ℝ)/(d j:ℝ)*f (m - j)<=((J7 a (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8)).get m:ℝ)/_d:=by
 rw[W0 a d hm,cast_sum,sum_div];refine sum_le_sum fun j hj=>?_;have h1:=ag.mp hj;have hdp:(0:R) < _d:=(by norm_num[_d]);have: (0:R) < d j:=by exact_mod_cast hd j
 exact (z (hf (m - j) (by omega)) (by positivity)).trans <|
  (by push_cast;ring:(m.choose j:R)/d j*((a.get (m - j):R)/_d) =
   (((m.choose j*a.get (m - j):ℕ):R)/d j)/_d) ▸ dr (cdiv_ge (hd j)) hdp.le
lemma _5 {m q:ℕ} {P':List ℕ} (a4:q ∉ P'.toFinset) (f:Finset ℕ->ℕ->ℝ):(∑ σ:Fin m->↑(q :: P').toFinset,Gt (q :: P').toFinset σ*f (_a (q :: P').toFinset σ) (_a (q :: P').toFinset σ).card)=(∑ σ':Fin m->↑P'.toFinset,Gt P'.toFinset σ'*f (_a P'.toFinset σ') (_a P'.toFinset σ').card)+∑ j∈Icc 1 m,(m.choose j:ℝ)/((q:ℝ) ^ j)*(∑ σ':Fin (m - j)->↑P'.toFinset,Gt P'.toFinset σ'*f (insert q (_a P'.toFinset σ')) ((_a P'.toFinset σ').card+1)):=by
 let F:=P'.toFinset;let F1:=insert q F;let fJ:Finset (Fin m)->Finset ℕ->R:=fun J S=>if J=∅ then f S S.card else f (insert q S) (S.card+1);have a6:(q :: P').toFinset=F1:=(by ext;simp[F,F1]);let a9:(Fin m->↑(q :: P').toFinset) ≃ (Fin m->↑F1):=⟨fun σ i=>⟨(σ i).val,a6 ▸ (σ i).2⟩,fun σ i=>⟨(σ i).val,a6.symm ▸ (σ i).2⟩,fun _=>rfl,fun _=>rfl⟩
 rw[Fintype.sum_equiv a9 _ (fun σ=>Gt F1 σ*f (_a F1 σ) (_a F1 σ).card) fun σ=>by
  have b6:_a F1 (a9 σ)=_a (q :: P').toFinset σ:=by ext;simp[_a,a9]
  rw[b6];rfl]
 let φ:(Fin m->↑F1)->Finset (Fin m):=fun σ=>univ.filter fun i=>(σ i).val=q;rw[← Finset.sum_fiberwise univ φ]
 have a8:∀ J:Finset (Fin m),
  (∑ σ∈univ.filter (fun σ=>φ σ=J),Gt F1 σ*f (_a F1 σ) (_a F1 σ).card) =
  (1/(q:R) ^ J.card)*∑ σ':Fin (m - J.card)->↑F,Gt F σ'*fJ J (_a F σ'):=fun J=>by
  let a3:({i:Fin m // i ∉ J}->↑F)->(Fin m->↑F1):=fun σ' i=>if hi:i∈J then ⟨q,mem_insert_self _ _⟩ else ⟨(σ' ⟨i,hi⟩).val,mem_insert_of_mem (σ' ⟨i,hi⟩).2⟩
  have b2:(∑ σ∈univ.filter (fun σ=>φ σ=J),Gt F1 σ*f (_a F1 σ) (_a F1 σ).card) =
   ∑ σ':{i:Fin m // i ∉ J}->↑F,(1/(q:R) ^ J.card)*(Gt F σ'*fJ J (_a F σ')):=
   (sum_bij (fun σ' _=>a3 σ') (fun σ' _=>l.mpr ⟨O _,by
    ext i;simp only[φ,l,O,true_and,a3];split_ifs with hi;simp[hi]
    exact ⟨fun hq'=>absurd (hq' ▸ (σ' ⟨i,hi⟩).2) a4,fun h=>absurd h hi⟩⟩)
    (fun _ _ _ _ heq=>by ext ⟨i,hi⟩;have:=congrFun heq i;simp only[a3,dif_neg hi,Subtype.mk.injEq] at this;exact this)
    (fun σ hσ=>by
     rcases l.mp hσ with ⟨_,rfl⟩;refine ⟨fun i=>⟨(σ i.1).val,(mem_insert.mp (σ i.1).2).resolve_left fun hq'=>i.2 (l.mpr ⟨O _,hq'⟩)⟩,O _,?_⟩
     ext i;dsimp only[a3];split_ifs with hi;exact (l.mp hi).2.symm;rfl)
    fun σ' _=>by
     have hw:Gt F1 (a3 σ')=(1/(q:R) ^ J.card)*Gt F σ':=by
      have hpr:=Finset.prod_filter_mul_prod_filter_not univ (·∈J) fun i=>(1:R)/(a3 σ' i).val;rw[show univ.filter (·∈J)=J by ext;simp] at hpr;have hp1:∏ i∈J,(1:R)/(a3 σ' i).val=1/(q:R) ^ J.card:=by rw[prod_congr rfl fun i hi=>by change (1:R)/(a3 σ' i).val=1/(q:R);simp[a3,hi],prod_const,one_div_pow]
      have hp2:∏ i∈univ.filter (· ∉ J),(1:R)/(a3 σ' i).val=Gt F σ':=
       (Finset.prod_bij (fun i _=>i.1) (fun i _=>l.mpr ⟨O _,i.2⟩) (fun _ _ _ _ h=>Subtype.ext h)
        (fun i hi=>⟨⟨i,(l.mp hi).2⟩,O _,rfl⟩) fun i _=>by simp[a3,i.2]).symm
      simp only[Gt,← hpr,hp1,hp2]
     have b7:q ∉ _a F σ':=fun h=>by rcases aH.mp h with ⟨i,_,hi⟩;exact a4 (hi ▸ (σ' i).2)
     by_cases hJ0:J=∅
     . have hs:_a F1 (a3 σ')=_a F σ':=by
        ext x;simp only[_a,aH,O,true_and,a3]
        exact ⟨fun ⟨i,hi⟩=>by have a5:i ∉ J:=(by simp[hJ0]);rw[dif_neg a5] at hi;exact ⟨⟨i,a5⟩,hi⟩,
         fun ⟨i,hi⟩=>⟨i.1,by simpa [dif_neg i.2] using hi⟩⟩
       rw[hs,hw];dsimp[fJ];rw[if_pos hJ0,mul_assoc]
     . have hs:_a F1 (a3 σ')=insert q (_a F σ'):=by
        ext x;simp only[_a,mem_insert,aH,O,true_and,a3];constructor
        . rintro ⟨i,hi⟩;by_cases a5:i∈J;exact .inl (by rw[dif_pos a5] at hi;exact hi.symm);exact .inr ⟨⟨i,a5⟩,by rw[dif_neg a5] at hi;exact hi⟩
        . rintro (rfl | ⟨i,hi⟩);obtain ⟨i0,hi0⟩:=nonempty_iff_ne_empty.mpr hJ0;exact ⟨i0,by simp[hi0]⟩
          exact ⟨i.1,by simpa [dif_neg i.2] using hi⟩
       rw[hs,card_insert_of_notMem b7,hw];dsimp[fJ];rw[if_neg hJ0,mul_assoc]).symm
  refine (b2.trans (mul_sum _ _ _).symm).trans (congrArg _ ?_);let eJ:=Fintype.equivFinOfCardEq (by rw[Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]:Fintype.card {i:Fin m // i ∉ J}=m - J.card);let b0:({i:Fin m // i ∉ J}->↑F) ≃ (Fin (m - J.card)->↑F):=⟨(· ∘ eJ.symm),(· ∘ eJ),fun _=>by ext;simp,fun _=>by ext;simp⟩;refine Fintype.sum_equiv b0 _ _ fun σ'=>?_;have hs:_a F (b0 σ')=_a F σ':=(by ext x;simp only[_a,aH,O,true_and,b0];exact ⟨fun ⟨k,hk⟩=>⟨eJ.symm k,hk⟩,fun ⟨i,hi⟩=>⟨eJ i,by simpa using hi⟩⟩);rw[hs];congr 1;exact (Fintype.prod_equiv eJ.symm _ _ fun _=>rfl).symm
 simp_rw [a8]
 rw[← Finset.sum_fiberwise_of_maps_to (s:=(univ:Finset (Finset (Fin m)))) (t:=range (m+1)) (g:=Finset.card)
  fun J _=>ae.mpr (Nat.lt_succ_of_le (J.card_le_univ.trans_eq (Fintype.card_fin m)))]
 rw[show range (m+1)=insert 0 (Icc 1 m) by ext;simp;omega,sum_insert (by simp)];let G:ℕ->R:=fun j=>∑ σ':Fin (m - j)->↑F,Gt F σ'*f (insert q (_a F σ')) ((_a F σ').card+1);congr 1
 . rw[show (univ.filter fun J:Finset (Fin m)=>J.card=0)={∅} by ext;simp[card_eq_zero],sum_singleton];simp[fJ,F];rfl
 . refine a0 rfl fun j hj=>?_;have b3:j≠0:=(by have:=ag.mp hj;omega);let Pj:Finset (Finset (Fin m)):=univ.filter fun J=>J.card=j
   calc (∑ J∈Pj,(1/(q:R) ^ J.card)*∑ σ':Fin (m - J.card)->↑F,Gt F σ'*fJ J (_a F σ'))
    = ∑ _J∈Pj,(1/(q:R) ^ j)*G j:=a0 rfl fun J hJ=>by have b1:=(l.mp hJ).2;have b4:J≠∅:=fun h=>b3 (by rw[← b1,h,card_empty]);rw[b1];simp_rw [fJ,if_neg b4];rfl
    _=_:=by
     rw[am,show Pj.card=m.choose j by
      rw[show Pj=Finset.powersetCard j univ by ext;simp[Pj,mem_powersetCard],card_powersetCard,Finset.card_univ,Fintype.card_fin],
      nsmul_eq_mul];ring
lemma Kg (q:ℕ) (a:V9):Wc a q=J7 a (q^(1+1)) (q^(2+1)) (q^(3+1)) (q^(4+1)) (q^(5+1)) (q^(6+1)) (q^(7+1)) (q^(8+1)):=by
 dsimp[Wc];simp only[pow_succ,pow_zero,one_mul]
lemma W5 (q:ℕ) (a:V9):Wd a q=J7 a (q^1) (q^2) (q^3) (q^4) (q^5) (q^6) (q^7) (q^8):=by
 dsimp[Wd];simp only[pow_succ,pow_zero,one_mul]
lemma W6 (q:ℕ) (a:V9):Wf a q=J7 a (_0 q*q^1) (_0 q*q^2) (_0 q*q^3) (_0 q*q^4) (_0 q*q^5) (_0 q*q^6) (_0 q*q^7) (_0 q*q^8):=by
 dsimp[Wf];simp only[pow_succ,pow_zero,one_mul]
lemma G8 {ι:Type*} [Fintype ι] {S:Finset ℕ} {q:ℕ} {σ:ι->↑S} (hq:q ∉ _a S σ):((∏ p∈insert q (_a S σ),p:ℕ):R)=(q:R)*(_h S σ:R):=by rw[prod_insert hq,cast_mul];rfl
lemma _w {ι:Type*} [Fintype ι] [DecidableEq ι] (P:List ℕ) (s:ℕ):_b ι P s=∑ σ:ι->↑P.toFinset,Gt P.toFinset σ*(if min 3 (_a P.toFinset σ).card=s then (1:R)/((∏ p∈_a P.toFinset σ,p:ℕ):R) else 0):=
 a0 rfl fun _ _=>by dsimp[_h];split_ifs <;> ring
lemma G5 {ι:Type*} [Fintype ι] [DecidableEq ι] (P:List ℕ) (s:ℕ):_j ι P s=∑ σ:ι->↑P.toFinset,Gt P.toFinset σ*(if (_a P.toFinset σ).card=s then (1:R) else 0):=
 a0 rfl fun _ _=>by split_ifs <;> ring
lemma Jm {ι:Type*} [Fintype ι] [DecidableEq ι] (P:List ℕ):_t ι P=∑ σ:ι->↑P.toFinset,Gt P.toFinset σ*((1:R)/((∏ p∈_a P.toFinset σ,p.sqrt:ℕ):R)):=
 a0 rfl fun _ _=>by dsimp[J3];ring
lemma Qv {q m a3:ℕ} (ht1:1<=a3) (ht2:a3<=2) {P':List ℕ} (hq:0 < q) (a4:q ∉ P'.toFinset) {ap ac:V9} (hm:m<=8) (hp:∀ k ≤ m,_b (Fin k) P' (a3 - 1)<=(ap.get k:ℝ)/_d) (hc:_b (Fin m) P' a3<=(ac.get m:ℝ)/_d):_b (Fin m) (q :: P') a3<=((ac.add (Wc ap q)).get m:ℝ)/_d:=by
 let F:=P'.toFinset
 rw[_w,_5 a4 fun S c=>if min 3 c=a3 then (1:R)/((∏ p∈S,p:ℕ):R) else 0,
  ← _w,Kg,V9.add_get,cast_add,add_div]
 refine add_le_add hc ((a0 rfl fun (j:ℕ) _=>by
  have a5:∀ σ':Fin (m - j)->↑F,
   Gt F σ'*(if min 3 ((_a F σ').card+1)=a3 then (1:R)/((∏ p∈insert q (_a F σ'),p:ℕ):R) else 0) =
   (1/(q:R))*(if min 3 (_a F σ').card=a3 - 1 then Gt F σ'/(_h F σ':R) else 0):=fun σ'=>by
   have a6:q ∉ _a F σ':=fun h=>by rcases aH.mp h with ⟨i,_,hi⟩;exact a4 (hi ▸ (σ' i).2)
   by_cases h0:(_a F σ').card=a3 - 1
   . rw[if_pos (by omega),if_pos (by omega),G8 a6];ring
   . rw[if_neg (by omega),if_neg (by omega)];ring
  dsimp only[F] at a5;simp_rw [a5,← mul_sum];dsimp only[_b];push_cast;rw[pow_succ];ring).trans_le
  (_o hm (fun j=>pow_pos hq (j+1)) fun k hk=>hp k (by omega)))
lemma Qw {q m a3:ℕ} (ht1:1<=a3) (ht2:a3<=2) {P':List ℕ} (hq:0 < q) (a4:q ∉ P'.toFinset) {ap ac:V9} (hm:m<=8) (hp:∀ k ≤ m,_j (Fin k) P' (a3 - 1)<=(ap.get k:ℝ)/_d) (hc:_j (Fin m) P' a3<=(ac.get m:ℝ)/_d):_j (Fin m) (q :: P') a3<=((ac.add (Wd ap q)).get m:ℝ)/_d:=by
 let F:=P'.toFinset
 rw[G5,_5 a4 fun _ c=>if c=a3 then (1:R) else 0,
  ← G5,W5,V9.add_get,cast_add,add_div]
 refine add_le_add hc ((a0 rfl fun (j:ℕ) _=>by
  rw[show (∑ σ':Fin (m - j)->↑F,Gt F σ'*(if (_a F σ').card+1=a3 then (1:R) else 0)) =
   _j (Fin (m - j)) P' (a3 - 1) from a0 rfl fun σ' _=>by
    dsimp only[F];by_cases h:(_a P'.toFinset σ').card+1=a3 <;> [rw[if_pos h,if_pos (by omega),mul_one];rw[if_neg h,if_neg (by omega),mul_zero]]]
  push_cast;rfl).trans_le (_o hm (fun j=>pow_pos hq j) fun k hk=>hp k (by omega)))
lemma Qp (P:List ℕ) (b2:P.Nodup) (hp:∀ q∈P,11<=q):∀ m ≤ 8,_b (Fin m) P 0<=((Gd P).l0.get m:ℝ)/_d/\_b (Fin m) P 1<=((Gd P).l1.get m:ℝ)/_d/\_b (Fin m) P 2<=((Gd P).l2.get m:ℝ)/_d/\_b (Fin m) P 3<=((Gd P).l3.get m:ℝ)/_d/\_j (Fin m) P 0<=((Gd P).c0.get m:ℝ)/_d/\_j (Fin m) P 1<=((Gd P).c1.get m:ℝ)/_d/\_j (Fin m) P 2<=((Gd P).c2.get m:ℝ)/_d/\_t (Fin m) P<=((Gd P).h.get m:ℝ)/_d:=by
 induction P with
 | nil =>
  intro m _;rcases m with _ | m'
  . have b0:(univ:Finset (Fin 0->↑([]:List ℕ).toFinset))={Fin.elim0}:=by
     ext σ;exact iff_of_true (O _) (mem_singleton.mpr (Subsingleton.elim _ _))
    simp only[_b,_j,_t,b0,sum_singleton,_a,Gt,_h,J3,
     Gd,W9,V9.get,Finset.univ_eq_empty,Finset.image_empty,card_empty,Finset.prod_empty,ite_true]
    norm_num[_d]
  . simp only[_b,_j,_t,List.toFinset_nil];have hz:∀ f:(Fin (m'+1)->↑(∅:Finset ℕ))->R,∑ σ,f σ=0:=fun f=>Finset.sum_eq_zero fun σ _=>absurd (σ 0).2 (notMem_empty _)
    repeat' constructor
    all_goals exact (hz _).trans_le (div_nonneg (cn _) (cn _))
 | cons q P' ih =>
  let F:=P'.toFinset;have hnd':=(nodup_cons.mp b2).2;have a3:q ∉ F:=(by simpa [F] using (nodup_cons.mp b2).1);have hp':∀ p∈P',11<=p:=fun p h=>hp p (mcm q h);have:= hp q mc0;have ih':=ih hnd' hp';intro m hm;set st':=Gd P';have a5:∀ k:ℕ,0 < q ^ k:=fun k=>pow_pos (by omega) k;have a4:0 < _0 q:=W1 (by omega);have a9:∀ {j:ℕ} (σ':Fin (m - j)->↑F),q ∉ _a F σ':=fun σ' h=>by rcases aH.mp h with ⟨i,_,hi⟩;exact a3 (hi ▸ (σ' i).2)
  have b7:_b (Fin m) (q :: P') 0<=((K3 q st').l0.get m:R)/_d:=by
   have hs:=_5 (m:=m) a3 fun S c=>if min 3 c=0 then (1:R)/((∏ p∈S,p:ℕ):R) else 0;have a8:∀ c,min 3 (c+1)≠0:=fun _=>by omega
   simp only[a8,↓reduceIte,mul_zero,sum_const_zero,add_zero] at hs;rw[_w,hs,← _w];exact (ih' m hm).1
  have b3:_b (Fin m) (q :: P') 3<=((K3 q st').l3.get m:R)/_d:=by
   have b1:=add_le_add (add_le_add (ih' m hm).2.2.2.1
    (_o hm (fun j=>a5 (j+1)) fun k hk=>(ih' k (by omega)).2.2.1))
    (_o hm (fun j=>a5 (j+1)) fun k hk=>(ih' k (by omega)).2.2.2.1)
   rw[_w,_5 (m:=m) a3 fun S c=>if min 3 c=3 then (1:R)/((∏ p∈S,p:ℕ):R) else 0,
    ← _w];dsimp only[K3]
   rw[Kg q st'.l2,Kg q st'.l3,V9.add_get,V9.add_get,cast_add,cast_add,add_div,add_div]
   refine ((congrArg (_b (Fin m) P' 3+·) ((a0 rfl fun (j:ℕ) _=>by
    have hc:∀ σ':Fin (m - j)->↑F,
     Gt F σ'*(if min 3 ((_a F σ').card+1)=3 then (1:R)/((∏ p∈insert q (_a F σ'),p:ℕ):R) else 0) =
     (1/(q:R))*((if min 3 (_a F σ').card=2 then Gt F σ'/(_h F σ':R) else 0) +
      (if min 3 (_a F σ').card=3 then Gt F σ'/(_h F σ':R) else 0)):=fun σ'=>by
     by_cases hc2:(_a F σ').card=2
     . rw[hc2,if_pos (by decide),if_pos (by decide),if_neg (by decide),G8 (a9 σ')];ring
     . by_cases hc3:3<=(_a F σ').card
       . rw[if_pos (by omega),if_neg (by omega),if_pos (by omega),G8 (a9 σ')];ring
       . simp[show min 3 ((_a F σ').card+1)≠3 by omega,show min 3 (_a F σ').card≠2 by omega,show min 3 (_a F σ').card≠3 by omega]
    dsimp only[F] at hc;simp_rw [hc,← mul_sum,sum_add_distrib,mul_add];dsimp only[_b];push_cast;rw[pow_succ];ring).trans
    sum_add_distrib)).trans (add_assoc _ _ _).symm).trans_le b1
  have b4:_j (Fin m) (q :: P') 0<=((K3 q st').c0.get m:R)/_d:=by have hs:=_5 (m:=m) a3 fun _ c=>if c=0 then (1:R) else 0;simp only[Nat.add_one_ne_zero,↓reduceIte,mul_zero,sum_const_zero,add_zero] at hs;rw[G5,hs,← G5];exact (ih' m hm).2.2.2.2.1
  have hH:_t (Fin m) (q :: P')<=((K3 q st').h.get m:R)/_d:=by
   have hs:=_5 (m:=m) a3 fun S _=>(1:R)/((∏ p∈S,p.sqrt:ℕ):R);rw[Jm,hs,← Jm]
   have a6:=add_le_add (le_refl (_t (Fin m) P')) <| sum_le_sum (s:=Icc 1 m) fun j hj=>by
    have hsum_le:∑ σ':Fin (m - j)->↑F,Gt F σ'*((1:R)/((∏ p∈insert q (_a F σ'),p.sqrt:ℕ):R)) <=
     (1/(_0 q:R))*_t (Fin (m - j)) P':=by
     dsimp only[_t];rw[mul_sum];refine sum_le_sum fun σ' _=>?_
     have hl:Gt F σ'*((1:R)/((∏ p∈insert q (_a F σ'),p.sqrt:ℕ):R)) =
      (1/(q.sqrt:R))*(Gt F σ'/(J3 F σ':R)):=by
      rw[prod_insert (a9 σ'),cast_mul];dsimp[J3];ring
     exact hl ▸ V (b5 (by exact_mod_cast a4) (by exact_mod_cast W4 q)) (af (aB fun _ _=>by positivity) (cn _))
    exact (z hsum_le (by positivity:(0:R)<=(m.choose j:R)/(q:R) ^ j)).trans_eq
     (show (m.choose j:R)/(q:R) ^ j*((1/(_0 q:R))*_t (Fin (m - j)) P') =
      (m.choose j:R)/((_0 q*q ^ j:ℕ):R)*_t (Fin (m - j)) P' by push_cast;ring)
   have b6:=_o (a:=st'.h) (d:=fun j=>_0 q*q ^ j) hm (fun j=>mul_pos a4 (a5 j))
    fun k hk=>(ih' k (by omega)).2.2.2.2.2.2.2
   dsimp only[K3];rw[W6,V9.add_get,cast_add,add_div];exact a6.trans (add_le_add (ih' m hm).2.2.2.2.2.2.2 b6)
  exact ⟨b7,
   Qv (by norm_num) (by norm_num) (by omega) a3 hm (fun k hk=>(ih' k (by omega)).1) (ih' m hm).2.1,
   Qv (by norm_num) (by norm_num) (by omega) a3 hm (fun k hk=>(ih' k (by omega)).2.1) (ih' m hm).2.2.1,
   b3,b4,
   Qw (by norm_num) (by norm_num) (by omega) a3 hm (fun k hk=>(ih' k (by omega)).2.2.2.2.1) (ih' m hm).2.2.2.2.2.1,
   Qw (by norm_num) (by norm_num) (by omega) a3 hm (fun k hk=>(ih' k (by omega)).2.2.2.2.2.1) (ih' m hm).2.2.2.2.2.2.1,
   hH⟩
structure DPTbl where
 mTot:List ℕ
 m12:List ℕ
 m3:List ℕ
 c12:List ℕ
 mh:List ℕ
 deriving DecidableEq
def We:ℕ->ℕ | 2=>0 | 3=>1 | 4=>2 | 5=>3 | 6=>4 | _=>5
def DPTbl.getK (l:List ℕ) (k:ℕ):ℕ:=l.getD (We k) 0
abbrev gk:=DPTbl.getK
private def ksList:List ℕ:=[2,3,4,5,6,8]
def W7:DPTbl:=
 let st:=G0
 ⟨ksList.map fun m=>cdiv (st.l0.get m+st.l1.get m+st.l2.get m+st.l3.get m) 1000000,
  ksList.map fun m=>cdiv (st.l1.get m+st.l2.get m) 1000000,
  ksList.map fun m=>cdiv (st.l3.get m) 1000000,
  ksList.map fun m=>cdiv (st.c1.get m+st.c2.get m) 1000000,
  ksList.map fun m=>cdiv (st.h.get m) 1000000⟩
private def dpTblLit:DPTbl:=
 ⟨[2615546220,284585437,36423857,5310655,862352,29255],
  [2615546220,266263095,30238219,3721962,487914,9635],
  [0,18322343,6185639,1588694,374439,19620],
  [1044258458790,90192847371,9422307328,1078988607,130638560,2179920],
  [33756654912,7710471085,1934185401,522688451,150182395,14378376]⟩
abbrev dL:=dpTblLit
private noncomputable def Wa_box : PLift (W7=dL) := ⟨by decide +kernel⟩
lemma Wa:W7=dL:=Wa_box.down
lemma W2 {k:ℕ} (hk:k∈ksList):Kv k<=gk dL.mTot k/\Qn k<=gk dL.m12 k/\Qt k<=gk dL.m3 k/\Q6 k<=gk dL.c12 k/\Qu k<=gk dL.mh k:=by
 rw[← Wa];simp only[ksList,mem_cons,List.not_mem_nil,or_false] at hk;rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
lemma Jn {m:ℕ} (hm:m<=8):_b (Fin m) qs1000 0+_b (Fin m) qs1000 1+_b (Fin m) qs1000 2+_b (Fin m) qs1000 3<=(Kv m:ℝ)/mScale/\_b (Fin m) qs1000 1+_b (Fin m) qs1000 2<=(Qn m:ℝ)/mScale/\_b (Fin m) qs1000 3<=(Qt m:ℝ)/mScale/\_j (Fin m) qs1000 1+_j (Fin m) qs1000 2<=(Q6 m:ℝ)/mScale/\_t (Fin m) qs1000<=(Qu m:ℝ)/mScale:=by
 have hdp:=Qp qs1000 Qm (fun q hq=>(qs1000_primes q hq).2.1) m hm;have a6:(_d:R)=1000000*mScale:=(by norm_num[_d,mScale]);have a5:(0:R) < mScale:=(by norm_num[mScale]);have a4:∀ a:ℕ,(a:R)/_d<=(cdiv a 1000000:R)/mScale:=fun a=>by rw[a6,div_mul_eq_div_div];exact dr (cdiv_ge (by norm_num)) a5.le
 have a3:∀ {a b:ℕ} {x y:R},x<=(a:R)/_d->y<=(b:R)/_d->x+y<=((a+b:ℕ):R)/_d:=
  fun hx hy=>by push_cast;rw[add_div];linarith
 dsimp only[Kv,Qn,Qt,Q6,Qu,G0]
 exact ⟨(a3 (a3 (a3 hdp.1 hdp.2.1) hdp.2.2.1) hdp.2.2.2.1).trans (a4 _),
  (a3 hdp.2.1 hdp.2.2.1).trans (a4 _),hdp.2.2.2.1.trans (a4 _),
  (a3 hdp.2.2.2.2.2.1 hdp.2.2.2.2.2.2.1).trans (a4 _),hdp.2.2.2.2.2.2.2.trans (a4 _)⟩
lemma _n {T:Finset ℕ} (hT:∀ p∈T,p.Prime) (x:ℕ):(∏ p∈T,p)∣x<->∀ p∈T,p∣x:=by
 classical
 induction T using Finset.induction with
 | empty=>simp
 | @insert a s ha ih =>
  have a4:=hT a (mem_insert_self _ _);have a3:∀ p∈s,p.Prime:=fun p hp=>hT p (mem_insert_of_mem hp);have hcop:Coprime a (∏ p∈s,p):=Coprime.prod_right fun b hb=>a4.coprime_iff_not_dvd.mpr fun hd=>ha ((prime_dvd_prime_iff_eq a4 (a3 b hb)).mp hd ▸ hb);rw[prod_insert ha];constructor
  . intro h p hp;rcases mem_insert.mp hp with rfl | hp;exact dvd_trans (dvd_mul_right _ _) h;exact (ih a3).mp (dvd_trans (dvd_mul_left _ _) h) p hp
  . intro h;exact hcop.mul_dvd_of_dvd_of_dvd (h a (mem_insert_self _ _)) ((ih a3).mpr fun p hp=>h p (mem_insert_of_mem hp))
lemma _k {q:ℕ} (hpr:q.Prime) (h11:11<=q):0 < q/\Coprime q 30:=by
 refine ⟨by omega,hpr.coprime_iff_not_dvd.mpr fun hd=>?_⟩;rw[show 30=2*3*5 by norm_num] at hd;rcases hpr.dvd_mul.mp hd with h23 | h5
 . rcases hpr.dvd_mul.mp h23 with h2 | h3
   . exact absurd ((prime_dvd_prime_iff_eq hpr (by decide)).mp h2) (by omega)
   . exact absurd ((prime_dvd_prime_iff_eq hpr (by decide)).mp h3) (by omega)
 . exact absurd ((prime_dvd_prime_iff_eq hpr (by decide)).mp h5) (by omega)
lemma Gy (T:Finset ℕ) (hT:T⊆qs1000.toFinset):0 < (∏ p∈T,p)/\Coprime (∏ p∈T,p) 30:=
 ⟨prod_pos fun p h=>(_k (qs1000_primes p (mtf.mp (hT h))).1 (qs1000_primes p (mtf.mp (hT h))).2.1).1,
  Coprime.prod_left fun p h=>(_k (qs1000_primes p (mtf.mp (hT h))).1 (qs1000_primes p (mtf.mp (hT h))).2.1).2⟩
lemma J4 (S:Finset ℕ) (k:ℕ):∑ x∈S,(W_Q x) ^ k=∑ σ:Fin k->↑qs1000.toFinset,Gt qs1000.toFinset σ*((S.filter (fun x=>_h qs1000.toFinset σ∣x)).card:ℝ):=by
 have hx:∀ x,(W_Q x) ^ k=∑ σ:Fin k->↑qsF,Gt qsF σ*(if _h qsF σ∣x then (1:R) else 0):=fun x=>by rw[show (W_Q x) ^ k=∏ _i:Fin k,W_Q x by simp,W_Q,← Finset.sum_coe_sort qsF,Fintype.prod_sum];refine a0 rfl fun σ _=>?_;have hpr:(∏ i:Fin k,if (σ i).val∣x then (1:R)/(σ i).val else 0)=Gt qsF σ*(if ∀ i:Fin k,(σ i).val∣x then 1 else 0):=(by by_cases hall:∀ i:Fin k,(σ i).val∣x;rw[if_pos hall,mul_one];exact prod_congr rfl fun i _=>if_pos (hall i);rw[if_neg hall,mul_zero];push Not at hall;obtain ⟨i0,hi0⟩:=hall;exact Finset.prod_eq_zero (O i0) (if_neg hi0));have a3:(∀ i:Fin k,(σ i).val∣x)<->_h qsF σ∣x:=(by rw[_h,_n fun p hp=>by rcases aH.mp hp with ⟨i,_,rfl⟩;exact (qs1000_primes _ (mtf.mp (σ i).2)).1];simp only[_a,aH,O,true_and];exact ⟨fun h p ⟨i,hi⟩=>hi ▸ h i,fun h i=>h _ ⟨i,rfl⟩⟩);simp only[hpr,a3]
 simp_rw [hx];rw[sum_comm];exact a0 rfl fun σ _=>by rw[← mul_sum,sum_boole]
lemma _1 {N rM:ℕ} {M:M4} {U_card:ℝ} (a3:0 < N) (hrM:((c4 M:ℝ)/30*(N:ℝ))<=(rM:ℝ)/S3*U_card):0 < U_card:=by
 by_contra h0;push Not at h0;have:(rM:R)/S3*U_card<=0:=mul_nonpos_of_nonneg_of_nonpos (af (cn _) (by norm_num[S3])) h0;have:(0:R) < (c4 M:R)/30*N:=mul_pos (div_pos (cp (c4_pos M)) (by norm_num)) (by exact_mod_cast a3);linarith
lemma Jp {d rM:ℕ} {x U_card:ℝ} (hd:0 < d) (hU:0<=U_card) (h:x*d<=(30:ℝ)*((rM:ℝ)/S3*U_card)):x<=((cdiv (30*rM) d:ℕ):ℝ)/S3*U_card:=by
 have hS3:(0:R) < S3:=(by norm_num[S3]);have a3:(0:R) < d:=(by exact_mod_cast hd);have h1:x<=((30*rM:ℕ):R)/d/S3*U_card:=(by rw[show ((30*rM:ℕ):R)/d/S3*U_card=(30*((rM:R)/S3*U_card))/d by push_cast;ring];exact (le_div_iff₀ a3).mpr h);exact h1.trans (V (dr (cdiv_ge hd) hS3.le) hU)
lemma _2 {a b:ℕ} {x y U_card:ℝ} (hU:0<=U_card) (_hx:0<=x) (hy:0<=y) (h1:x<=(a:ℝ)/S3*U_card) (h2:y<=(b:ℝ)/mScale):x*y<=(cdiv (b*a) S3:ℝ)/mScale*U_card:=by
 have hS3:0 < S3:=(by norm_num[S3]);have hmS:(0:R) < mScale:=by norm_num[mScale]
 calc x*y<=((a:R)/S3*U_card)*((b:R)/mScale):=mul_le_mul h1 h2 hy (mul_nonneg (af (cn _) (by positivity)) hU)
  _=(((b*a:ℕ):R)/S3)/mScale*U_card:=by rw[cast_mul];ring
  _<=_:=V (dr (cdiv_ge hS3) hmS.le) hU
lemma Jq {ι:Type*} [Fintype ι] {S:Finset ℕ} (σ:ι->↑S):0<=Gt S σ:=aB fun _ _=>by positivity
lemma Gu {ι:Type*} [Fintype ι] [DecidableEq ι] (P:List ℕ) (s:ℕ):0<=_b ι P s:=by
 dsimp only[_b];exact sum_nonneg fun σ _=>by split_ifs <;> [exact af (Jq σ) (cn _);exact le_rfl]
lemma Qx {ι:Type*} [Fintype ι] [DecidableEq ι] (P:List ℕ) (s:ℕ):0<=_j ι P s:=by
 dsimp only[_j];exact sum_nonneg fun σ _=>by split_ifs <;> [exact Jq σ;exact le_rfl]
lemma Ju {N:ℕ} (hN:25000<=N) {isOdd:Bool} {M:M4} {S:Finset ℕ} (hS:S⊆pc4 N isOdd M) {U_card:ℝ} {rM k:ℕ} (a9:1<=k) (b3:k<=8) (hrM:((c4 M:ℝ)/30*(N:ℝ))<=(rM:ℝ)/S3*U_card):∑ x∈S,(W_Q x) ^ k<=((cdiv (Qn k*rM) S3+cdiv (cdiv (30*rM) N*Q6 k) S3+cdiv (cdiv (30*rM) ((if isOdd then 1 else 2)*g4 M*c4 M)*Qt k) S3:ℕ):ℝ)/mScale*U_card:=by
 have hS3:(0:R) < S3:=(by norm_num[S3]);let S0:=qsF;have a3:=_1 (by omega:0 < N) hrM;let gf:=(if isOdd then 1 else 2)*g4 M;have a4:0 < gf:=by dsimp[gf];cases isOdd <;> exact mul_pos (by decide) (by rcases M with ⟨a,b⟩;cases a <;> cases b <;> decide)
 rw[J4]
 have a6:∀ σ:Fin k->↑S0,
  Gt S0 σ*((S.filter (fun x=>_h S0 σ∣x)).card:R) <=
  if min 3 (_a S0 σ).card=1\/min 3 (_a S0 σ).card=2 then
   ((c4 M:R)/30*N)*(Gt S0 σ/_h S0 σ)+c4 M*Gt S0 σ
  else (N:R)/gf*(Gt S0 σ/_h S0 σ):=fun σ=>by
  rcases Gy _ (fun p hp=>by rcases aH.mp hp with ⟨i,_,rfl⟩;exact (σ i).2) with ⟨hd_pos,hd_cop⟩;change 0 < _h S0 σ at hd_pos;change Coprime (_h S0 σ) 30 at hd_cop;split_ifs with h12
  . have hc:=(abs_le.mp (crt_div_class_card4 N (_h S0 σ) hd_pos hd_cop isOdd M)).2;have b2:((S.filter (fun x=>_h S0 σ∣x)).card:R)<=(c4 M:R)/30*N/_h S0 σ+c4 M:=(cl (C (filter_subset_filter _ hS)):((S.filter (fun x=>_h S0 σ∣x)).card:R)<=_).trans (by linarith);exact (z b2 (Jq σ)).trans_eq (by ring)
  . have hdiv:((N/(gf*_h S0 σ):ℕ):R)<=(N:R)/((gf*_h S0 σ:ℕ):R):=
     (le_div_iff₀ (by exact_mod_cast mul_pos a4 hd_pos)).mpr (by exact_mod_cast dml N _)
    have b4:((S.filter (fun x=>_h S0 σ∣x)).card:R)<=(N:R)/gf/_h S0 σ:=
     (show ((S.filter (fun x=>_h S0 σ∣x)).card:R)<=((N/(gf*_h S0 σ):ℕ):R) by
      exact_mod_cast (C (filter_subset_filter _ hS)).trans (Gc N (_h S0 σ) hd_pos hd_cop isOdd M)).trans
      (hdiv.trans_eq (by push_cast;ring))
    exact (z b4 (Jq σ)).trans_eq (by ring)
 have hcomb:(∑ σ:Fin k->↑S0,if min 3 (_a S0 σ).card=1\/min 3 (_a S0 σ).card=2 then
  ((c4 M:R)/30*N)*(Gt S0 σ/_h S0 σ)+c4 M*Gt S0 σ
  else (N:R)/gf*(Gt S0 σ/_h S0 σ)) =
  ((c4 M:R)/30*N)*(_b (Fin k) qs1000 1+_b (Fin k) qs1000 2) +
   c4 M*(_j (Fin k) qs1000 1+_j (Fin k) qs1000 2)+(N:R)/gf*_b (Fin k) qs1000 3:=by
  simp only[_b,_j,mul_add,← sum_add_distrib,mul_sum];refine a0 rfl fun σ _=>?_;have:1<=(_a S0 σ).card:=card_pos.mpr ⟨(σ ⟨0,a9⟩).val,aH.mpr ⟨⟨0,a9⟩,O _,rfl⟩⟩;have:min 3 (_a S0 σ).card<=3:=min_le_left _ _
  by_cases h1:(_a S0 σ).card=1 <;> [simp[S0,h1];by_cases h2:(_a S0 σ).card=2 <;>
   [simp[S0,h2];simp[S0,show min 3 (_a S0 σ).card=3 by omega,h1,h2]]]
 have hdp:=Jn b3;have hc4':(c4 M:R)<=((cdiv (30*rM) N:ℕ):R)/S3*U_card:=Jp (by omega) a3.le (by linarith);have a5:(N:R)/gf<=((cdiv (30*rM) (gf*c4 M):ℕ):R)/S3*U_card:=Jp (mul_pos a4 (c4_pos M)) a3.le (by push_cast;rw[show (N:R)/gf*(gf*c4 M)=30*((c4 M:R)/30*N) by field_simp [nz a4]];linarith);have b1:=_2 a3.le (by positivity) (add_nonneg (Gu _ _) (Gu _ _)) hrM hdp.2.1;have b0:=_2 a3.le (by positivity) (add_nonneg (Qx _ _) (Qx _ _)) hc4' hdp.2.2.2.1;have a8:=_2 a3.le (by positivity) (Gu _ _) a5 hdp.2.2.1;have hsum_bd:=(sum_le_sum fun σ _=>a6 σ).trans_eq hcomb
 exact hsum_bd.trans (by
  dsimp only[gf] at *;rw[Nat.mul_comm (Q6 k)] at b0;rw[Nat.mul_comm (Qt k)] at a8
  push_cast at a8 ⊢;simp only[add_div,add_mul];linarith only [b1,b0,a8])
lemma Kb {N_lo N:ℕ} (hNlo0:0 < N_lo) (hNlo:N_lo<=N) (hN:25000<=N) {isOdd:Bool} {M:M4} {S:Finset ℕ} (hS:S⊆pc4 N isOdd M) {U_card:ℝ} {rM k:ℕ} (b8:k<=8) (hrM:((c4 M:ℝ)/30*(N:ℝ))<=(rM:ℝ)/S3*U_card):∑ x∈S,(W_Q x) ^ k<=((cdiv (Kv k*rM) S3+cdiv (cdiv (30*rM) (N_lo.sqrt)*Qu k) S3:ℕ):ℝ)/mScale*U_card:=by
 let S0:=qsF;have hS3:(0:R) < S3:=(by norm_num[S3]);have a3:=_1 (by omega:0 < N) hrM;have b1:0 < N_lo.sqrt:=sqrt_pos.mpr hNlo0;rw[J4]
 have a9:∀ σ:Fin k->↑S0,
  Gt S0 σ*((S.filter (fun x=>_h S0 σ∣x)).card:R) <=
  ((c4 M:R)/30*N)*(Gt S0 σ/_h S0 σ)+c4 M*sr N*(Gt S0 σ/J3 S0 σ):=fun σ=>by
  have hsub:_a S0 σ⊆S0:=fun p hp=>by rcases aH.mp hp with ⟨i,_,rfl⟩;exact (σ i).2
  rcases Gy _ hsub with ⟨a4,a6⟩;change 0 < _h S0 σ at a4;have b3:0 < J3 S0 σ:=prod_pos fun p hp=>sqrt_pos.mpr (by have:=(qs1000_primes p (mtf.mp (hsub hp))).2.1;omega);by_cases hdN:_h S0 σ<=N
  . have a5:(J3 S0 σ:R)<=sr N:=le_sqrt_of_sq_le <| by
     exact_mod_cast (show J3 S0 σ ^ 2<=_h S0 σ by
      dsimp[J3,_h];rw[sq,← Finset.prod_mul_distrib];exact Finset.prod_le_prod' fun p _=>sqrt_le p).trans hdN
    have h1:(1:R)<=sr N/J3 S0 σ:=(one_le_div (by exact_mod_cast b3)).mpr a5;have hc:=(abs_le.mp (crt_div_class_card4 N (_h S0 σ) a4 a6 isOdd M)).2;have h2:=z h1 (by exact_mod_cast (c4_pos M).le:(0:R)<=c4 M);rw[mul_one,← mul_div_assoc] at h2
    have b4:((S.filter (fun x=>_h S0 σ∣x)).card:R) <=
     (c4 M:R)/30*N/_h S0 σ+c4 M*sr N/J3 S0 σ:=
     (cl (C (filter_subset_filter _ hS)):((S.filter (fun x=>_h S0 σ∣x)).card:R) <=
      ((pc4 N isOdd M).filter (fun x=>_h S0 σ∣x)).card).trans (by linarith)
    exact (z b4 (Jq σ)).trans_eq (by ring)
  . have hf:S.filter (fun x=>_h S0 σ∣x)=∅:=Finset.filter_eq_empty_iff.mpr fun x hx b9=>by
     have b7:=ag.mp (l.mp (hS hx)).1;have:=le_of_dvd b7.1 b9;omega
    rw[hf,card_empty,cast_zero,mul_zero];exact add_nonneg (mul_nonneg (by positivity) (af (Jq σ) (cn _))) (mul_nonneg (by positivity) (af (Jq σ) (cn _)))
 have b0:(∑ σ:Fin k->↑S0,(((c4 M:R)/30*N)*(Gt S0 σ/_h S0 σ)+c4 M*sr N*(Gt S0 σ/J3 S0 σ))) =
  ((c4 M:R)/30*N)*(_b (Fin k) qs1000 0+_b (Fin k) qs1000 1+_b (Fin k) qs1000 2+_b (Fin k) qs1000 3) +
   c4 M*sr N*_t (Fin k) qs1000:=by
  have c3:(∑ σ:Fin k->↑S0,Gt S0 σ/(_h S0 σ:R)) =
   _b (Fin k) qs1000 0+_b (Fin k) qs1000 1+_b (Fin k) qs1000 2+_b (Fin k) qs1000 3:=by
   simp only[_b,← sum_add_distrib];refine a0 rfl fun σ _=>?_;have:min 3 (_a S0 σ).card<=3:=min_le_left _ _
   rcases (show min 3 (_a S0 σ).card=0\/min 3 (_a S0 σ).card=1 \/
    min 3 (_a S0 σ).card=2\/min 3 (_a S0 σ).card=3 by omega) with h | h | h | h <;> simp[S0,h]
  rw[sum_add_distrib,← mul_sum,← mul_sum,c3];rfl
 have hdp:=Jn b8;have a8:(c4 M:R)*sr N<=((cdiv (30*rM) (N_lo.sqrt):ℕ):R)/S3*U_card:=by have hsqr:(N_lo.sqrt:R)<=sr N:=le_sqrt_of_sq_le (by rw[sq];exact_mod_cast (sqrt_le N_lo).trans hNlo);have h1:(c4 M:R)*sr N*sr N<=c4 M*N:=(by rw[mul_assoc,mul_self_sqrt (by exact_mod_cast (by omega:0<=N))]);exact Jp b1 a3.le <| (z hsqr (by positivity)).trans (h1.trans (by linarith))
 have:= _2 a3.le (by positivity)
  (add_nonneg (add_nonneg (add_nonneg (Gu _ _) (Gu _ _)) (Gu _ _)) (Gu _ _)) hrM hdp.1
 have b2:0<=_t (Fin k) qs1000:=sum_nonneg fun σ _=>af (Jq σ) (cn _);have b6:=_2 a3.le (by positivity) b2 a8 hdp.2.2.2.2;have hsum_bd:=(sum_le_sum fun σ _=>a9 σ).trans_eq b0;exact hsum_bd.trans (by rw[Nat.mul_comm (Qu k)] at b6;push_cast;simp only[add_div,add_mul];linarith)
private def ewMaskNat (tbl:DPTbl) (N_lo sq_lo:ℕ) (isEven:Bool) (M:Mask4) (rM k:ℕ):ℕ:=
 let c_div:=cdiv (30*rM) N_lo;let crt_sq:=cdiv (30*rM) sq_lo
 let fac3:=cdiv (30*rM) ((if isEven then 2 else 1)*g4 M*c4 M)
 min (cdiv (DPTbl.getK tbl.m12 k*rM) S3+cdiv (c_div*DPTbl.getK tbl.c12 k) S3+cdiv (fac3*DPTbl.getK tbl.m3 k) S3)
  (cdiv (DPTbl.getK tbl.mTot k*rM) S3+cdiv (crt_sq*DPTbl.getK tbl.mh k) S3)
lemma Kc {a b₁ b₂:ℕ} (hb1:0 < b₁) (hb:b₁<=b₂):cdiv a b₂<=cdiv a b₁:=by
 by_cases ha:a=0;subst ha;simp[cdiv,div_eq_of_lt (by omega:b₂ - 1 < b₂),div_eq_of_lt (by omega:b₁ - 1 < b₁)]
 dsimp[cdiv];rw[show a+b₂ - 1=(a - 1)+1*b₂ by omega,show a+b₁ - 1=(a - 1)+1*b₁ by omega,
  Nat.add_mul_div_right _ _ (by omega:0 < b₂),Nat.add_mul_div_right _ _ hb1]
 exact Nat.add_le_add_right (Nat.div_le_div_left hb hb1) 1
lemma _3 {a₁ a₂ b:ℕ} (h:a₁<=a₂):cdiv a₁ b<=cdiv a₂ b:=
 div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h b) 1)
private lemma ewMaskNat_sound {N_lo sq_lo N:ℕ} (hsq:sq_lo=Nat.sqrt N_lo)
 (hNlo0:0 < N_lo) (hNlo:N_lo ≤ N) (hN:25000 ≤ N) {isOdd:Bool} {M:Mask4}
 {S:Finset ℕ} (hS:S⊆parityClass4 N isOdd M) {U_card:ℝ} {rM k:ℕ} (hk:k∈ksList)
 (hrM:((c4 M:ℝ)/30*(N:ℝ)) ≤ (rM:ℝ)/S3*U_card):
 ∑ x∈S,(W_Q x) ^ k ≤ (ewMaskNat dpTblLit N_lo sq_lo (!isOdd) M rM k:ℝ)/mScale*U_card:=by
 subst hsq;have hU:=(_1 (by omega:0 < N) hrM).le;have hk':=hk;simp only[ksList,mem_cons,List.not_mem_nil,or_false] at hk';have a8:1<=k:=by rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
 have a6:k<=8:=by rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
 have hb:=Ju hN hS a8 a6 hrM;have hs:=Kb hNlo0 hNlo hN hS a6 hrM;dsimp only[ewMaskNat];have hl:=W2 hk;rw[show (if isOdd then 1 else 2)=if !isOdd then 2 else 1 by cases isOdd <;> rfl] at hb
 have a4:=Nat.add_le_add (Nat.add_le_add (_3 (b:=S3) (mul_le_mul_right rM hl.2.1))
  (_3 (b:=S3) (Nat.mul_le_mul (Kc (a:=30*rM) hNlo0 hNlo) hl.2.2.2.1)))
  (_3 (b:=S3) (mul_le_mul_left (cdiv (30*rM) ((if !isOdd then 2 else 1)*g4 M*c4 M)) hl.2.2.1))
 have a5:=Nat.add_le_add (_3 (b:=S3) (mul_le_mul_right rM hl.1)) (_3 (b:=S3) (mul_le_mul_left (cdiv (30*rM) (N_lo.sqrt)) hl.2.2.2.2));have a3:(0:R)<=mScale:=by norm_num[mScale]
 rcases le_total (cdiv (gk dL.m12 k*rM) S3+cdiv (cdiv (30*rM) N_lo*gk dL.c12 k) S3 +
  cdiv (cdiv (30*rM) ((if !isOdd then 2 else 1)*g4 M*c4 M)*gk dL.m3 k) S3)
  (cdiv (gk dL.mTot k*rM) S3+cdiv (cdiv (30*rM) (N_lo.sqrt)*gk dL.mh k) S3) with h | h
 . rw[min_eq_left h];exact hb.trans (V (dr (by exact_mod_cast a4) a3) hU)
 . rw[min_eq_right h];exact hs.trans (V (dr (by exact_mod_cast a5) a3) hU)
lemma four_nbr_pow_mean {α:Type*} {F:Finset α} (hF:F.card ≤ 4) {f:α → ℝ} (hf:∀ v∈F,0 ≤ f v) {k:ℕ} (hk:1 ≤ k):(∑ v∈F,f v) ^ k ≤ (4:ℝ) ^ (k - 1)*∑ v∈F,(f v) ^ k:=by
 by_cases hFe:F=∅;· subst hFe;simp[zero_pow (by omega:k≠0)]
 have a4:(0:R) < F.card:=(by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hFe));have a3:=(convexOn_pow (𝕜:=R) k).map_sum_le (t:=F) (w:=fun _=>(1:R)/F.card)
  (fun _ _=>by positivity) (by simp[a4.ne']) hf
 simp only[smul_eq_mul,← mul_sum] at a3;have a5:=z a3 (pow_nonneg a4.le k);have h1:(F.card:R) ^ k*((1/(F.card:R)*∑ v∈F,f v) ^ k)=(∑ v∈F,f v) ^ k:=by rw[mul_pow,← mul_assoc,← mul_pow,mul_one_div_cancel a4.ne',one_pow,one_mul]
 have h2:(F.card:R) ^ k*(1/(F.card:R)*∑ v∈F,(f v) ^ k)=(F.card:R) ^ (k - 1)*∑ v∈F,(f v) ^ k:=by
  rcases k with _ | k';· omega
  rw[Nat.add_sub_cancel,pow_succ];field_simp [a4.ne']
 rw[h1,h2] at a5;exact a5.trans (V (pow_le_pow_left₀ a4.le (by exact_mod_cast hF) _) (sum_nonneg fun v hv=>pow_nonneg (hf v hv) k))
lemma tail_ge1009_le {N_hi r_tail x:ℕ} (hx1:1 ≤ x) (hxN:x ≤ N_hi) (hr:N_hi < 1009 ^ r_tail):(x.primeFactors.filter (1009 ≤ ·)).card ≤ r_tail - 1:=by
 set T:=x.primeFactors.filter (1009<=·)
 have hle:1009 ^ T.card<=x:=
  (show 1009 ^ T.card=∏ _p∈T,1009 by simp).trans_le
   ((Finset.prod_le_prod' fun p hp=>(l.mp hp).2).trans
    (le_of_dvd hx1 ((Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd x))))
 have hc:=(Nat.pow_lt_pow_iff_right (by norm_num:1 < 1009)).mp (hle.trans_lt (hxN.trans_lt hr));omega
lemma G6 {L:List ℕ} (b0:L.Pairwise (· < ·)) (a8:∀ x∈L,0 < x) {r:ℕ} (hr:r<=L.length) {S:Finset ℕ} (a6:S⊆L.toFinset) (b2:r<=S.card):(L.take r).prod<=∏ x∈S,x:=by
 induction L generalizing r S with
 | nil=>simp at hr;subst hr;simp[subset_empty.mp (by simpa using a6)]
 | cons a t ih =>
  have a3:=pwc.mp b0;have a4:∀ x∈t,0 < x:=fun x hx=>a8 x (mcm _ hx);rcases r with _ | r'
  . simp;exact Finset.one_le_prod' fun x hx=>a8 x (mtf.mp (a6 hx))
  . by_cases haS:a∈S
    . have hS':S.erase a⊆t.toFinset:=fun x hx =>
       mtf.mpr ((mem_cons.mp (mtf.mp (a6 (Finset.mem_of_mem_erase hx)))).resolve_left
        fun h=>Finset.ne_of_mem_erase hx h)
      have a5:=ih a3.2 a4 (by simp at hr;omega) hS' (by rw[card_erase_of_mem haS];omega);rw[take_succ_cons,prod_cons,← Finset.mul_prod_erase S (fun x=>x) haS];exact mul_le_mul_left a a5
    . have hS':S⊆t.toFinset:=fun x hx =>
       mtf.mpr ((mem_cons.mp (mtf.mp (a6 hx))).resolve_left fun h=>haS (h ▸ hx))
      have b1:r' < t.length:=(b2.trans (C hS')).trans (toFinset_card_le t);have a5:=ih a3.2 a4 b1 hS' b2;have a9:(t.take (r'+1)).prod=(t.take r').prod*t[r']:=(by rw[List.take_succ_eq_append_getElem b1,List.prod_append,List.prod_singleton]);refine Nat.le_trans ?_ a5;rw[take_succ_cons,prod_cons,a9,mul_comm a];exact mul_le_mul_left _ (a3.1 _ (List.getElem_mem _)).le
lemma qs1000_dvd_count_le {N_hi rq x:ℕ} (hx1:1 ≤ x) (hxN:x ≤ N_hi) (hrq:N_hi < (qs1000.take (rq+1)).prod):(qs1000.toFinset.filter (·∣x)).card ≤ rq:=by
 by_contra hgt;push Not at hgt;set S:=qsF.filter (·∣x);have: S.card<=qs1000.length:=(C (filter_subset _ _)).trans (toFinset_card_le qs1000);have hpr:=G6 _9 (fun q hq=>by have:=(qs1000_primes q hq).2.1;omega)
  (by omega) (filter_subset _ _) hgt
 have a3:(∏ p∈S,p)∣x:=(_n
  (fun p hp=>(qs1000_primes p (mtf.mp (l.mp hp).1)).1) x).mpr fun p hp=>(l.mp hp).2
 exact absurd ((hpr.trans (le_of_dvd hx1 a3)).trans hxN) (not_le_of_gt hrq)
def _4 (N_hi prod:ℕ):List ℕ->ℕ
 | []=>0 | q :: t=>if prod*q<=N_hi then 1+_4 N_hi (prod*q) t else 0
lemma Q7 {N_hi p:ℕ} (_hp:0 < p) {L:List ℕ} (a6:L.Pairwise (· < ·)) (b0:∀ x∈L,0 < x) {S:Finset ℕ} (a8:S⊆L.toFinset) (a4:p*(∏ x∈S,x)<=N_hi):S.card<=_4 N_hi p L:=by
 by_contra hgt;push Not at hgt;have: S.card<=L.length:=(C a8).trans (toFinset_card_le L);have a5:=G6 a6 b0 (by omega) a8 hgt
 have a9:∀ k p0 L0,k=_4 N_hi p0 L0+1->k<=L0.length->N_hi < p0*(L0.take k).prod:=by
  intro k p0 L0 hk a3;induction L0 generalizing k p0 with
  | nil=>simp[_4] at hk;subst hk;simp at a3
  | cons q t ih =>
   dsimp[_4] at hk;split_ifs at hk with hq
   . rw[show k=(k - 1)+1 by omega,take_succ_cons,prod_cons,← mul_assoc];exact ih (k - 1) (p0*q) (by omega) (by simp at a3;omega)
   . subst hk;simp;omega
 have h1:=(mul_le_mul_left p a5).trans a4;have h2:=a9 (_4 N_hi p L+1) p L rfl (by omega);simp only[Nat.succ_eq_add_one] at h1 h2;omega
def J8 (N_hi tc c_div q1 q2 s_max:ℕ):List ℕ->ℕ
 | []=>0
 | q3 :: t=>if q1*q2*q3 > N_hi then 0
  else if S3*(q2*q3+q1*q3+(s_max - 2)*q1*q2) < tc*q1*q2*q3 then 0
  else (cdiv S3 (q1*q2*q3)+c_div)+J8 N_hi tc c_div q1 q2 s_max t
def Gh (N_hi tc c_div q1:ℕ):List ℕ->ℕ
 | []=>0
 | q2 :: t2=>if q1*q2 > N_hi then 0
  else let s_max:=2+_4 N_hi (q1*q2) t2
   if S3*(q2+(s_max - 1)*q1) < tc*q1*q2 then 0
   else let pd:=cdiv S3 (q1*q2)+c_div
    (if S3*(q1+q2)>=tc*q1*q2\/s_max<=2 then pd else min pd (J8 N_hi tc c_div q1 q2 s_max t2)) +
     Gh N_hi tc c_div q1 t2
def Gk (N_hi tc c_div:ℕ):List ℕ->ℕ
 | []=>0 | q1 :: t1=>if q1*q1 > N_hi then 0 else Gh N_hi tc c_div q1 t1+Gk N_hi tc c_div t1
def exactCoverR3 (N_hi tc c_div:ℕ):ℕ:=Gk N_hi tc c_div qs1000
def _g (c_div:ℕ) (L:List ℕ):ℕ:=(L.map fun d=>cdiv S3 d+c_div).sum
lemma G9 (c_div d:ℕ) (L:List ℕ):_g c_div (d :: L)=(cdiv S3 d+c_div)+_g c_div L:=by simp[_g]
lemma _x (c_div:ℕ) (A B:List ℕ):_g c_div (A ++ B)=_g c_div A+_g c_div B:=by simp[_g]
def _y (N_hi tc q1 q2 s_max:ℕ):List ℕ->List ℕ
 | []=>[]
 | q3 :: t=>if q1*q2*q3 > N_hi then []
  else if S3*(q2*q3+q1*q3+(s_max - 2)*q1*q2) < tc*q1*q2*q3 then []
  else (q1*q2*q3) :: _y N_hi tc q1 q2 s_max t
def _q (N_hi tc c_div q1:ℕ):List ℕ->List ℕ
 | []=>[]
 | q2 :: t2=>if q1*q2 > N_hi then []
  else let s_max:=2+_4 N_hi (q1*q2) t2
   if S3*(q2+(s_max - 1)*q1) < tc*q1*q2 then []
   else let a3:=_y N_hi tc q1 q2 s_max t2
    (if S3*(q1+q2)>=tc*q1*q2\/s_max<=2 then [q1*q2]
     else if cdiv S3 (q1*q2)+c_div<=_g c_div a3 then [q1*q2] else a3) ++
      _q N_hi tc c_div q1 t2
def _s (N_hi tc c_div:ℕ):List ℕ->List ℕ
 | []=>[] | q1 :: t1=>if q1*q1 > N_hi then [] else _q N_hi tc c_div q1 t1 ++ _s N_hi tc c_div t1
lemma Gv (N_hi tc c_div q1 q2 s_max:ℕ) (L:List ℕ):_g c_div (_y N_hi tc q1 q2 s_max L)=J8 N_hi tc c_div q1 q2 s_max L:=by
 induction L with
 | nil=>rfl
 | cons _ _ ih=>dsimp[_y,J8];split_ifs <;> [rfl;rfl;rw[G9,ih]]
lemma Kh (N_hi tc c_div q1:ℕ) (L:List ℕ):_g c_div (_q N_hi tc c_div q1 L)=Gh N_hi tc c_div q1 L:=by
 induction L with
 | nil=>rfl
 | cons q2 t2 ih =>
  dsimp[_q,Gh];split_ifs with _ _ _ h4
  . rfl
  . rfl
  . rw[_x,G9,show _g c_div []=0 from rfl,Nat.add_zero,ih]
  . rw[_x,G9,show _g c_div []=0 from rfl,Nat.add_zero,ih];congr 1;rw[Gv] at h4;exact (min_eq_left h4).symm
  . rw[_x,Gv,ih];congr 1;rw[Gv] at h4;exact (min_eq_right (Nat.le_of_not_le h4)).symm
lemma Kk (N_hi tc c_div:ℕ) (L:List ℕ):_g c_div (_s N_hi tc c_div L)=Gk N_hi tc c_div L:=by
 induction L with
 | nil=>rfl
 | cons _ _ ih=>dsimp[_s,Gk];split_ifs <;> [rfl;rw[_x,Kh,ih]]
lemma Kd {N_hi tc c_div:ℕ} {L:List ℕ} (hL:∀ q∈L,q.Prime/\11<=q):∀ d∈_s N_hi tc c_div L,0 < d/\Coprime d 30:=by
 have a8:∀ q1 q2 s_max L0,q1.Prime->11<=q1->q2.Prime->11<=q2->(∀ q∈L0,q.Prime/\11<=q) ->
  ∀ d∈_y N_hi tc q1 q2 s_max L0,0 < d/\Coprime d 30:=fun q1 q2 s_max L0 hp1 h11 hp2 b2 a3=>by
  rcases _k hp1 h11 with ⟨hp10,hc1⟩;rcases _k hp2 b2 with ⟨a5,hc2⟩
  induction L0 with
  | nil=>intro _ h;simp[_y] at h
  | cons q3 t ih =>
   intro d hd;dsimp[_y] at hd;split_ifs at hd <;> [simp at hd;simp at hd;skip]
   rcases mem_cons.mp hd with rfl | hd
   . rcases _k (a3 q3 mc0).1 (a3 q3 mc0).2 with ⟨hp30,b1⟩;exact ⟨mul_pos (mul_pos hp10 a5) hp30,(hc1.mul_left hc2).mul_left b1⟩
   . exact ih (fun q hq=>a3 q (mcm _ hq)) d hd
 have a9:∀ q1 L0,q1.Prime->11<=q1->(∀ q∈L0,q.Prime/\11<=q) ->
  ∀ d∈_q N_hi tc c_div q1 L0,0 < d/\Coprime d 30:=fun q1 L0 hp1 h11 a3=>by
  rcases _k hp1 h11 with ⟨hp10,hc1⟩
  induction L0 with
  | nil=>intro _ h;simp[_q] at h
  | cons q2 t2 ih =>
   have a6:=_k (a3 q2 mc0).1 (a3 q2 mc0).2;have h12:∀ d∈[q1*q2],0 < d/\Coprime d 30:=fun _ hm => (List.mem_singleton.mp hm).symm ▸ ⟨mul_pos hp10 a6.1,hc1.mul_left a6.2⟩;have b0:=a8 q1 q2 (2+_4 N_hi (q1*q2) t2) t2 hp1 h11 (a3 q2 mc0).1 (a3 q2 mc0).2
    (fun q hq=>a3 q (mcm _ hq))
   have a4:=ih fun q hq=>a3 q (mcm _ hq);intro d hd;dsimp[_q] at hd;split_ifs at hd
   . simp at hd
   . simp at hd
   . exact (mem_append.mp hd).elim (h12 d) (a4 d)
   . exact (mem_append.mp hd).elim (h12 d) (a4 d)
   . exact (mem_append.mp hd).elim (b0 d) (a4 d)
 induction L with
 | nil=>intro _ h;simp[_s] at h
 | cons q1 t1 ih =>
  intro d hd;dsimp[_s] at hd;split_ifs at hd;· simp at hd
  exact (mem_append.mp hd).elim (a9 q1 t1 (hL q1 mc0).1 (hL q1 mc0).2
   (fun q hq=>hL q (mcm _ hq)) d) (ih (fun q hq=>hL q (mcm _ hq)) d)
lemma J5 {tc d n:ℕ} (hd:0 < d) (h:(tc:ℝ)/S3<=(n:ℝ)/d):tc*d<=S3*n:=by
 have hS3:(0:R) < S3:=(by norm_num[S3]);have:=mul_le_mul_of_nonneg_right h (by positivity:(0:R)<=S3*d);have a3:(d:R)≠0:=by exact_mod_cast hd.ne'
 exact_mod_cast (show (tc:R)*d<=S3*n from calc (tc:R)*d=((tc:R)/S3)*(S3*d):=by field_simp [hS3.ne']
  _<=((n:R)/d)*(S3*d):=this
  _=S3*n:=by field_simp [a3])
lemma _6 {h:ℕ} {t:List ℕ} (a3:(h :: t).Pairwise (· < ·)) {q:ℕ} {Pr:List ℕ} (a4:(q :: Pr).Pairwise (· < ·)) (a8:∀ p∈q :: Pr,p∈h :: t) (a5:q∈t):∀ p∈q :: Pr,p∈t:=fun p hp=>(mem_cons.mp (a8 p hp)).resolve_left fun a6=>by
 subst a6;rcases mem_cons.mp hp with hpq | hpt
 . exact absurd hpq ((pwc.mp a3).1 q a5).ne
 . have:=(pwc.mp a4).1 p hpt;have:=(pwc.mp a3).1 q a5;omega
lemma Km {R:List ℕ} {a3:ℕ} (hq:∀ p∈R,a3<=p) (hqpos:0 < a3):(∑ p∈R.toFinset,(1:ℝ)/p)<=(R.length:ℝ)/a3:=by
 have h1:(∑ p∈R.toFinset,(1:ℝ)/p)<=∑ _p∈R.toFinset,(1:ℝ)/a3:=sum_le_sum fun p hp=>dl (by norm_num) (cp hqpos) (by exact_mod_cast hq p (mtf.mp hp));exact h1.trans <| (by simp[div_eq_mul_inv]:∑ _p∈R.toFinset,(1:ℝ)/a3=(R.toFinset.card:ℝ)/a3) ▸
  dr (by exact_mod_cast toFinset_card_le R) (by positivity)
lemma Jy {tc a b k:ℕ} (ha:0 < a) (hb:0 < b) (h:(tc:R)/S3<=1/a+(k:R)/b):tc*a*b<=S3*(b+k*a):=by
 have h1:=J5 (n:=b+k*a) (mul_pos ha hb) <| h.trans_eq <| by push_cast;field_simp [nz ha,nz hb]
 rwa[mul_assoc tc a b]
lemma Qq {tc q1 q2 h k:ℕ} (a3:0 < q1) (a4:0 < q2) (hh:0 < h) (hs:(tc:R)/S3<=1/q1+1/q2+(k:R)/h):tc*q1*q2*h<=S3*(q2*h+q1*h+k*q1*q2):=by
 have h1:=J5 (n:=q2*h+q1*h+k*q1*q2) (mul_pos (mul_pos a3 a4) hh) <| hs.trans_eq <| by push_cast;field_simp [nz a3,nz a4,nz hh]
 rwa[mul_assoc tc q1 q2,mul_assoc tc]
lemma Jc {h q:ℕ} {t Pr:List ℕ} (a4:(h :: t).Pairwise (· < ·)) (a5:∀ p∈q :: Pr,p∈h :: t) (a6:∀ p∈Pr,1<=p) {M N_hi:ℕ} (a3:M*(q :: Pr).prod<=N_hi):h<=q/\M*h<=N_hi:=by
 have hq:h<=q:=by rcases mem_cons.mp (a5 q mc0) with rfl | hqt;exact le_rfl;exact ((pwc.mp a4).1 q hqt).le
 exact ⟨hq,(mul_le_mul_left M (hq.trans (Nat.le_mul_of_pos_right q (List.one_le_prod_of_one_le a6)))).trans (by simpa [prod_cons] using a3)⟩
lemma Gz {h q:ℕ} {Pr:List ℕ} (hh:0 < h) (hq:h<=q) (a3:(q :: Pr).Pairwise (· < ·)):(∑ p∈(q :: Pr).toFinset,(1:ℝ)/p)<=((q :: Pr).length:ℝ)/h:=
 Km (R:=q :: Pr) (fun p hp=>by rcases mem_cons.mp hp with rfl | hpt;exact hq;exact hq.trans ((pwc.mp a3).1 p hpt).le) hh
lemma Kn {N_hi tc q1 q2 s_max:ℕ} (b3:1<=q1) (b6:q1 < q2) {L:List ℕ} (a4:L.Pairwise (· < ·)) (b0:∀ q∈L,q2 < q) {q3:ℕ} {Pr:List ℕ} (a3:(q3 :: Pr).Pairwise (· < ·)) (a8:∀ p∈q3 :: Pr,p∈L) (a9:q1*q2*(q3 :: Pr).prod<=N_hi) (b4:1+Pr.length<=s_max - 2) (hsum:(tc:ℝ)/S3<=1/q1+1/q2+∑ p∈(q3 :: Pr).toFinset,(1:ℝ)/p):∃ d∈_y N_hi tc q1 q2 s_max L,d∣q1*q2*(q3 :: Pr).prod:=by
 induction L with
 | nil=>exact absurd (a8 q3 mc0) (by simp)
 | cons h t ih =>
  have:= b0 h mc0;have a6:0 < h:=(by omega);obtain ⟨hq3_ge,hNle⟩:=Jc a4 a8 (fun p hp=>by have:=(pwc.mp a3).1 p hp;omega) a9
  have a5:¬ S3*(q2*h+q1*h+(s_max - 2)*q1*q2) < tc*q1*q2*h:=by
   have b2:=Gz a6 hq3_ge a3;have b1:((q3 :: Pr).length:R)<=(s_max - 2:ℕ):=(by exact_mod_cast (by simp;omega:(q3 :: Pr).length<=s_max - 2));exact Nat.not_lt_of_ge <| Qq b3 (by omega) a6 <| by linarith [b2.trans (dr b1 (by positivity))]
  dsimp[_y];rw[if_neg (by omega),if_neg a5];rcases mem_cons.mp (a8 q3 mc0) with heq | hqt
  . subst heq;exact ⟨q1*q2*q3,mc0,Pr.prod,by ring⟩
  . obtain ⟨d,hd,hdv⟩:=ih (pwc.mp a4).2 (fun q hq=>b0 q (mcm _ hq)) (_6 a4 a3 a8 hqt);exact ⟨d,mcm _ hd,hdv⟩
lemma K4 {N_hi tc c_div q1:ℕ} (b9:11<=q1) {L:List ℕ} (a4:L.Pairwise (· < ·)) (b2:∀ q∈L,q1 < q) {q2:ℕ} {Pr:List ℕ} (a3:(q2 :: Pr).Pairwise (· < ·)) (b1:∀ p∈q2 :: Pr,p∈L) (a8:q1*(q2 :: Pr).prod<=N_hi) (hsum:(tc:ℝ)/S3<=1/q1+∑ p∈(q2 :: Pr).toFinset,(1:ℝ)/p):∃ d∈_q N_hi tc c_div q1 L,d∣q1*(q2 :: Pr).prod:=by
 induction L with
 | nil=>exact absurd (b1 q2 mc0) (by simp)
 | cons h t ih =>
  have hh1:=b2 h mc0;have a6:0 < h:=(by omega);obtain ⟨hq2_ge,hNle⟩:=Jc a4 b1 (fun p hp=>by have:=(pwc.mp a3).1 p hp;omega) a8;have a5:∀ p∈Pr,p∈t:=fun p hp=>(mem_cons.mp (b1 p (mcm _ hp))).resolve_left fun b7=>by subst b7;have:=(pwc.mp a3).1 p hp;omega
  have a9:Pr.length<=_4 N_hi (q1*h) t:=by
   have b6:=(pwc.mp a3).2.imp fun h=>ne_of_lt h;have hpr:(q1*h)*(∏ p∈Pr.toFinset,p)<=N_hi:=by rw[show ∏ p∈Pr.toFinset,p=Pr.prod by simpa using List.prod_toFinset id b6];exact (mul_le_mul_right _ (mul_le_mul_left q1 hq2_ge)).trans (by simpa [prod_cons,mul_assoc] using a8)
   exact (List.toFinset_card_of_nodup b6).symm.trans_le <| Q7 (mul_pos (by omega) a6)
    (pwc.mp a4).2 (fun q hq=>by have:=b2 q (mcm _ hq);omega)
    (fun p hp=>mtf.mpr (a5 p (mtf.mp hp))) hpr
  set s_max:=2+_4 N_hi (q1*h) t
  have b0:¬ S3*(h+(s_max - 1)*q1) < tc*q1*h:=by
   have b4:=Gz a6 hq2_ge a3;have b3:((q2 :: Pr).length:R)<=(s_max - 1:ℕ):=(by exact_mod_cast (by simp[s_max];omega:(q2 :: Pr).length<=s_max - 1));exact Nat.not_lt_of_ge <| Jy (by omega) a6 <| by linarith [b4.trans (dr b3 (by positivity))]
  dsimp[_q];rw[if_neg (by omega),if_neg b0];rcases mem_cons.mp (b1 q2 mc0) with heq | hqt
  . subst heq;by_cases hc:S3*(q1+q2)>=tc*q1*q2\/s_max<=2
    . rw[if_pos hc];exact ⟨q1*q2,mem_append_left _ mc0,Pr.prod,by ring⟩
    . rw[if_neg hc];push Not at hc;by_cases hpd:cdiv S3 (q1*q2)+c_div<=_g c_div (_y N_hi tc q1 q2 s_max t)
      . rw[if_pos hpd];exact ⟨q1*q2,mem_append_left _ mc0,Pr.prod,by ring⟩
      . rw[if_neg hpd];rcases Pr with _ | ⟨q3,Pr'⟩
        . exact absurd ((Jy (k:=1) (by omega) (by omega) (by simpa using hsum)).trans_eq (by ring)) (Nat.not_le_of_gt hc.1)
        . have b8:q2 ∉ (q3 :: Pr').toFinset:=fun hm=>by have:=(pwc.mp a3).1 q2 (mtf.mp hm);omega
          have hsum':(tc:R)/S3<=1/q1+1/q2+∑ p∈(q3 :: Pr').toFinset,(1:R)/p:=by rw[show (q2 :: q3 :: Pr').toFinset=insert q2 (q3 :: Pr').toFinset by ext;simp,sum_insert b8] at hsum;linarith
          obtain ⟨d,hd,hdv⟩:=Kn (s_max:=s_max) (by omega) hh1 (pwc.mp a4).2
           (fun q hq=>(pwc.mp a4).1 q hq) (pwc.mp a3).2 a5
           (by simpa [prod_cons,mul_assoc] using a8) (by dsimp[s_max];simp only[List.length_cons] at a9;omega) hsum'
          exact ⟨d,mem_append_left _ hd,by simpa [prod_cons,mul_assoc] using hdv⟩
  obtain ⟨d,hd,hdv⟩:=ih (pwc.mp a4).2 (fun q hq=>b2 q (mcm _ hq)) (_6 a4 a3 b1 hqt);exact ⟨d,List.mem_append_right _ hd,hdv⟩
lemma K5 {N_hi tc c_div:ℕ} {L:List ℕ} (a4:L.Pairwise (· < ·)) (a8:∀ q∈L,11<=q) {q1 q2:ℕ} {Pr:List ℕ} (a3:(q1 :: q2 :: Pr).Pairwise (· < ·)) (a6:∀ p∈q1 :: q2 :: Pr,p∈L) (a9:(q1 :: q2 :: Pr).prod<=N_hi) (hsum:(tc:R)/S3<=∑ p∈(q1 :: q2 :: Pr).toFinset,(1:R)/p):∃ d∈_s N_hi tc c_div L,d∣(q1 :: q2 :: Pr).prod:=by
 induction L with
 | nil=>exact absurd (a6 q1 mc0) (by simp)
 | cons h t ih =>
  have a5:h<=q1:=by rcases mem_cons.mp (a6 q1 mc0) with rfl | hqt;exact le_rfl;exact ((pwc.mp a4).1 q1 hqt).le
  have b0:=(pwc.mp a3).1 q2 mc0;have h1:1<=Pr.prod:=List.one_le_prod_of_one_le fun p hp=>by have:=(pwc.mp a3).1 p (mcm _ hp);have:=a8 q1 (a6 q1 mc0);omega
  have: h*h<=N_hi:=(Nat.mul_le_mul a5 ((a5.trans b0.le).trans (Nat.le_mul_of_pos_right q2 h1))).trans
   (by simpa [prod_cons] using a9)
  dsimp[_s];rw[if_neg (by omega)];rcases mem_cons.mp (a6 q1 mc0) with heq | hqt
  . subst heq;have hsub:∀ p∈q2 :: Pr,p∈t:=fun p hp=>(mem_cons.mp (a6 p (mcm _ hp))).resolve_left fun _=>by have:=(pwc.mp a3).1 p hp;omega
    have b1:q1 ∉ (q2 :: Pr).toFinset:=fun hm=>by have:=(pwc.mp a3).1 q1 (mtf.mp hm);omega
    rw[show (q1 :: q2 :: Pr).toFinset=insert q1 (q2 :: Pr).toFinset by ext;simp,sum_insert b1] at hsum;obtain ⟨d,hd,hdv⟩:=K4 (a8 q1 mc0) (pwc.mp a4).2
     (fun q hq=>(pwc.mp a4).1 q hq) (pwc.mp a3).2 hsub (by simpa [prod_cons] using a9) hsum
    exact ⟨d,mem_append_left _ hd,by simpa [prod_cons] using hdv⟩
  . obtain ⟨d,hd,hdv⟩:=ih (pwc.mp a4).2 (fun q hq=>a8 q (mcm _ hq))
     (_6 a4 a3 a6 hqt)
    exact ⟨d,List.mem_append_right _ hd,hdv⟩
lemma Jv {L:List ℕ} (f:ℕ->ℕ):∑ d∈L.toFinset,f d<=(L.map f).sum:=by
 induction L with
 | nil=>simp
 | cons a t ih =>
  simp only[List.toFinset_cons,List.map_cons,List.sum_cons];by_cases ha:a∈t.toFinset;· rw[Finset.insert_eq_of_mem ha];exact ih.trans (Nat.le_add_left _ _)
  . rw[sum_insert ha];exact Nat.add_le_add_left ih (f a)
lemma exactCoverR3_sound {N_lo N_hi N tc rM:ℕ} (hNlo0:0 < N_lo) (hNlo:N_lo ≤ N) (hNhi:N ≤ N_hi) (hN:25000 ≤ N) (htc:130000000 ≤ tc) {isOdd:Bool} {M:Mask4} {S:Finset ℕ} (hS:S⊆parityClass4 N isOdd M) (hrM:((c4 M:ℝ)/30*(N:ℝ)) ≤ (rM:ℝ)/S3*(S.card:ℝ)):((S.filter (fun y=>(tc:ℝ)/S3 ≤ W_Q y)).card:ℝ) ≤ (cdiv (rM*exactCoverR3 N_hi tc (cdiv (30*S3) N_lo)) S3:ℝ)/S3*(S.card:ℝ):=by
 set c_div:=cdiv (30*S3) N_lo;set b2:=_s N_hi tc c_div qs1000;have b3:=_1 (by omega:0 < N) hrM;have hS3:(0:R) < S3:=(by norm_num[S3]);have hNpos:(0:R) < N:=by exact_mod_cast (by omega:0 < N)
 have a9:S.filter (fun y=>(tc:R)/S3<=W_Q y)⊆b2.toFinset.biUnion fun d=>(pc4 N isOdd M).filter (d∣·):=by
  intro y hy;rcases l.mp hy with ⟨hyS,b7⟩;have b4:=ag.mp (l.mp (hS hyS)).1;set P:=qs1000.filter fun p=>decide (p∣y) with hP_def;have a3:P⊆qs1000:=List.filter_sublist.subset;have a5:P.Pairwise (· < ·):=_9.sublist List.filter_sublist;have b0:=a5.imp fun h=>ne_of_lt h;have a4:W_Q y=∑ p∈P.toFinset,(1:R)/p:=(by rw[show P.toFinset=qsF.filter (·∣y) by ext;simp[hP_def],W_Q,sum_filter]);have h13:(130000000:R)/S3<=(tc:R)/S3:=dr (by exact_mod_cast htc) hS3.le;rcases hP2:P with _ | ⟨q1,_ | ⟨q2,Pr⟩⟩
  . rw[hP2] at a4;simp at a4;linarith [show (0:R) < 130000000/S3 by positivity]
  . rw[hP2] at a4 a3;have:(1:R)/q1<=1/11:=dl (by norm_num) (by norm_num) (by exact_mod_cast (qs1000_primes q1 (a3 mc0)).2.1);linarith [show (1/11:R) < 130000000/S3 by norm_num[S3],show W_Q y=1/(q1:R) by simpa using a4]
  . rw[hP2] at a4 a3 a5 b0
    have a8:(q1 :: q2 :: Pr).prod∣y:=by
     rw[← (by simpa using List.prod_toFinset id b0:∏ p∈(q1 :: q2 :: Pr).toFinset,p=(q1 :: q2 :: Pr).prod)];exact (_n (fun p hp=>(qs1000_primes p (a3 (mtf.mp hp))).1) y).mpr fun p hp=>by have:=mtf.mp hp;rw[← hP2,hP_def] at this;exact decide_eq_true_eq.mp (List.mem_filter.mp this).2
    obtain ⟨d,hd,hdv⟩:=K5 (c_div:=c_div) _9 (fun q hq=>(qs1000_primes q hq).2.1)
     a5 a3 ((le_of_dvd b4.1 a8).trans (b4.2.trans hNhi)) (a4 ▸ b7)
    exact ab.mpr ⟨d,mtf.mpr hd,l.mpr ⟨hS hyS,hdv.trans a8⟩⟩
 have hcast:((S.filter (fun y=>(tc:R)/S3<=W_Q y)).card:R) <=
  ∑ d∈b2.toFinset,(((pc4 N isOdd M).filter (d∣·)).card:R):=by
  exact_mod_cast (C a9).trans card_biUnion_le
 have a6:(0:R)<=(rM:R)/S3*S.card:=by have:=c4_pos M;linarith [show (0:R) < (c4 M:R)/30*N by positivity]
 have b1:∀ d∈b2.toFinset,(((pc4 N isOdd M).filter (d∣·)).card:R) <=
  ((rM:R)/S3*S.card)*(((cdiv S3 d+c_div:ℕ):R)/S3):=fun d hd=>by
  rcases Kd (N_hi:=N_hi) (tc:=tc) (c_div:=c_div)
   (fun q hq=>⟨(qs1000_primes q hq).1,(qs1000_primes q hq).2.1⟩) d (mtf.mp hd) with ⟨hd_pos,hd_cop⟩
  have hcrt:=(abs_le.mp (crt_div_class_card4 N d hd_pos hd_cop isOdd M)).2;have b8:=((dr hrM (by positivity:(0:R)<=d)).trans_eq (div_eq_mul_one_div _ _)).trans
   (z (by simpa using _m (a:=1) hd_pos) a6)
  have h2:(c4 M:R)<=((rM:R)/S3*S.card)*(30/(N:R)):=by rw[mul_div_assoc',le_div_iff₀ hNpos];linarith
  have b6:=h2.trans (z ((dl (by norm_num) (cp hNlo0) (cl hNlo)).trans
   (_m (a:=30) hNlo0)) a6)
  exact (by linarith:(((pc4 N isOdd M).filter (d∣·)).card:R)<=((rM:R)/S3*S.card)*((cdiv S3 d:R)/S3+c_div/S3)).trans_eq
   (by push_cast;ring)
 have h1:=sum_le_sum fun d hd=>b1 d hd;rw[← mul_sum,← sum_div] at h1
 have h2:(∑ d∈b2.toFinset,((cdiv S3 d+c_div:ℕ):R))<=exactCoverR3 N_hi tc c_div:=
  by exact_mod_cast (Jv (fun d=>cdiv S3 d+c_div)).trans_eq (Kk N_hi tc c_div qs1000)
 refine hcast.trans ((h1.trans (z (dr h2 hS3.le) a6)).trans ?_);rw[show ((rM:R)/S3*S.card)*((exactCoverR3 N_hi tc c_div:R)/S3)=(((rM*exactCoverR3 N_hi tc c_div:ℕ):R)/S3)/S3*S.card by push_cast;ring];exact V (dr (cdiv_ge (by norm_num[S3])) hS3.le) b3.le
def _8 (k x lo hi a4:ℕ):ℕ:=
 match a4 with
 | 0=>hi
 | fuel'+1=>if lo>=hi then hi else let a3:=(lo+hi)/2
  if x<=a3 ^ k then _8 k x lo a3 fuel' else _8 k x (a3+1) hi fuel'
def Qy (k x:ℕ):ℕ:=_8 k x 0 S3 32
lemma W8 {k x:ℕ} (hx:x<=S3 ^ k):x<=(Qy k x) ^ k:=by
 have a4:∀ a3 lo hi,lo<=hi->x<=hi ^ k->x<=(_8 k x lo hi a3) ^ k:=fun a3=>by
  induction a3 with
  | zero=>intro _ _ _ h;exact h
  | succ _ ih=>intro lo hi _ hhi;dsimp[_8];split_ifs with _ hm;exact hhi;exact ih lo _ (by omega) hm;exact ih _ hi (by omega) hhi
 exact a4 32 0 S3 (Nat.zero_le _) hx
private lemma equivOfDisj {α β ι:Type*} [DecidableEq α] [DecidableEq β] [Fintype ι] [DecidableEq ι]
 {S:Finset α} {T:Finset β} (P:ι → Finset α) (Q:ι → Finset β)
 (hPU:S=univ.biUnion P) (hQU:T=univ.biUnion Q)
 (hPd:∀ i j,i≠j → Disjoint (P i) (P j)) (hQd:∀ i j,i≠j → Disjoint (Q i) (Q j))
 (hcard:∀ i,(P i).card=(Q i).card):
 Nonempty { σ:↥S ≃ ↥T // ∀ i (a:α),a∈P i → (haS:a∈S) → (σ ⟨a,haS⟩).val∈Q i }:=by
 have a9:Nonempty (∀ i:ι,↥(P i) ≃ ↥(Q i)):=⟨fun i=>Fintype.equivOfCardEq (by simp[hcard i])⟩;rcases a9 with ⟨e⟩;have a4:∀ a∈S,∃ i,a∈P i:=fun a ha=>by rw[hPU] at ha;rcases ab.mp ha with ⟨i,_,hi⟩;exact ⟨i,hi⟩
 let a3:∀ a:↥S,{ i:ι // a.1∈P i }:=fun a=>⟨Classical.choose (a4 a.1 a.2),Classical.choose_spec (a4 a.1 a.2)⟩;let a5:↥S->↥T:=fun a=>⟨(e (a3 a).1 ⟨a.1,(a3 a).2⟩).1,hQU ▸ ab.mpr ⟨(a3 a).1,O _,(e (a3 a).1 ⟨a.1,(a3 a).2⟩).2⟩⟩
 have hmem:∀ (i:ι) (a:α) (ha:a∈P i) (haS:a∈S),
  (a5 ⟨a,haS⟩).1∈Q i/\∃ h:a∈P i,(a5 ⟨a,haS⟩).1=(e i ⟨a,h⟩).1:=fun i a ha haS=>by
  have heq:(a3 ⟨a,haS⟩).1=i:=by_contra fun h=>X.mp (hPd _ _ h) (a3 ⟨a,haS⟩).2 ha;set j:=(a3 ⟨a,haS⟩).1;set hj:=(a3 ⟨a,haS⟩).2;change (e j ⟨a,hj⟩).1∈Q i/\∃ h:a∈P i,(e j ⟨a,hj⟩).1=(e i ⟨a,h⟩).1;subst heq;exact ⟨(e j ⟨a,hj⟩).2,hj,rfl⟩
 have hinj:Function.Injective a5:=fun ⟨x1,hx1⟩ ⟨x2,hx2⟩ h=>by
  obtain ⟨i1,hi1⟩:=a4 x1 hx1;obtain ⟨i2,hi2⟩:=a4 x2 hx2;obtain ⟨hq1,_,he1⟩:=hmem i1 x1 hi1 hx1;obtain ⟨hq2,_,he2⟩:=hmem i2 x2 hi2 hx2;have hv:(a5 ⟨x1,hx1⟩).1=(a5 ⟨x2,hx2⟩).1:=congrArg Subtype.val h;have a8:i1=i2:=by_contra fun h=>X.mp (hQd _ _ h) hq1 (hv ▸ hq2);subst a8;exact Subtype.ext (congrArg (fun x:↥(P i1)=>x.1) ((e i1).injective (Subtype.ext (he1.symm.trans (hv.trans he2)))))
 have a6:Function.Surjective a5:=fun b=>by obtain ⟨i,_,hi⟩:=ab.mp (by rw[← hQU];exact b.2);set a0:=(e i).symm ⟨b.1,hi⟩;have haS:a0.1∈S:=hPU ▸ ab.mpr ⟨i,O _,a0.2⟩;exact ⟨⟨a0.1,haS⟩,Subtype.ext ((hmem i a0.1 a0.2 haS).2.choose_spec.trans (congrArg Subtype.val ((e i).apply_symm_apply ⟨b.1,hi⟩)))⟩
 exact ⟨⟨Equiv.ofBijective a5 ⟨hinj,a6⟩,fun i a ha haS=>(hmem i a ha haS).1⟩⟩
private lemma seven_not_dvd_of_E_wild4 {N e:ℕ} (hN:25000 ≤ N) (he:e∈E_wild4 N):¬ 7∣e:=by
 rcases aH.mp he with ⟨p,hp,rfl⟩;rcases l.mp hp with ⟨_,hpr,hsq⟩;have:=le_sqrt.mpr (by omega:158*158<=N);intro h7;rcases (by decide:Nat.Prime 7).dvd_mul.mp h7 with h72 | h7p
 . omega
 . have:=(prime_dvd_prime_iff_eq (by decide) hpr).mp h7p;omega
private def stripVStart (_c₁ c₂ c₃ c₄:ℕ):Mask4 → ℕ
 | (false,true)=>0 | (false,false)=>c₂ | (true,false)=>c₃ | (true,true)=>c₄
private def stripVEnd (N c₁ _c₂ c₃ c₄:ℕ):Mask4 → ℕ
 | (false,true)=>c₁ | (false,false)=>c₃ | (true,false)=>c₄ | (true,true)=>N
private def stripUEnd (N c₁ _c₂ c₃ c₄ m:ℕ):Mask4 → ℕ
 | (false,true)=>c₁ | (false,false)=>c₃ - m | (true,false)=>c₄ - m | (true,true)=>N
private def stripCut7 (d01 d00 d10 d11:ℕ):Mask4 → ℕ
 | (false,true)=>d01 | (false,false)=>d00 | (true,false)=>d10 | (true,true)=>d11
private structure GoodEvenBij (m n W:ℕ) where
 E_safe:Finset ℕ
 hE_sub:E_safe⊆E_wild4 (m*n)
 hE_card:E_safe.card=W
 c₁:ℕ
 c₂:ℕ
 c₃:ℕ
 c₄:ℕ
 d01:ℕ
 d00:ℕ
 d10:ℕ
 d11:ℕ
 hc₁_safe:c₁+2*m ≤ c₂
 h01_lo:m ≤ d01
 h01_hi:d01+m ≤ c₁
 h00_lo:c₂+m ≤ d00
 h00_hi:d00+2*m ≤ c₃
 h10_lo:c₃+m ≤ d10
 h10_hi:d10+2*m ≤ c₄
 h11_lo:c₄+m ≤ d11
 h11_hi:d11+m ≤ m*n
 σ:V_set m n ≃ evenLabels (m*n)
 hVsafe_card:(V_slice m n c₁ c₂).card=W
 hV_safe:∀ v,(hv:v∈V_set m n) → c₁ ≤ colIdx v → colIdx v < c₂ → (σ ⟨v,hv⟩).val∈E_safe
 hV_border:∀ v,(hv:v∈V_set m n) →
  ((c₁ ≤ colIdx v ∧ colIdx v < c₁+m) ∨ (c₂ - m ≤ colIdx v ∧ colIdx v < c₂)) →
  (σ ⟨v,hv⟩).val∈E_wild4_hi (m*n)
 hV_strip_card:∀ D,(V_slice m n (stripVStart c₁ c₂ c₃ c₄ D) (stripVEnd (m*n) c₁ c₂ c₃ c₄ D)).card =
  (E'_class4 (m*n) E_safe D).card
 hV_7:∀ D v,(hv:v∈V_set m n) →
  stripVStart c₁ c₂ c₃ c₄ D ≤ colIdx v → colIdx v < stripCut7 d01 d00 d10 d11 D →
  (σ ⟨v,hv⟩).val∈(E'_class4 (m*n) E_safe D).filter (fun e=>7∣e)
 hV_not7:∀ D v,(hv:v∈V_set m n) →
  stripCut7 d01 d00 d10 d11 D ≤ colIdx v → colIdx v < stripVEnd (m*n) c₁ c₂ c₃ c₄ D →
  (σ ⟨v,hv⟩).val∈(E'_class4 (m*n) E_safe D).filter (fun e=>¬ 7∣e)
 hR00:∃ R⊆(E'_class4 (m*n) E_safe (false,false)).filter (fun e=>¬ 7∣e),
  R.card=(V_slice m n (c₃ - m) c₃).card ∧
  (∀ r∈R,∀ e∈((E'_class4 (m*n) E_safe (false,false)).filter (fun e=>¬ 7∣e)) \ R,W_Q r ≤ W_Q e) ∧
  (∀ v,(hv:v∈V_set m n) → c₃ - m ≤ colIdx v → colIdx v < c₃ → (σ ⟨v,hv⟩).val∈R)
 hR10:∃ R⊆(E'_class4 (m*n) E_safe (true,false)).filter (fun e=>¬ 7∣e),
  R.card=(V_slice m n (c₄ - m) c₄).card ∧
  (∀ r∈R,∀ e∈((E'_class4 (m*n) E_safe (true,false)).filter (fun e=>¬ 7∣e)) \ R,W_Q r ≤ W_Q e) ∧
  (∀ v,(hv:v∈V_set m n) → c₄ - m ≤ colIdx v → colIdx v < c₄ → (σ ⟨v,hv⟩).val∈R)
private def idxVFn (m c₁ c₂ c₃ c₄ d01 d00 d10 d11 k:ℕ):Fin 12:=
 if k < c₁ then (if k < d01 then 0 else 1)
 else if k < c₂ then (if k < c₁+m ∨ c₂ - m ≤ k then 2 else 3)
 else if k < c₃ then (if k < d00 then 4 else if k < c₃ - m then 5 else 6)
 else if k < c₄ then (if k < d10 then 7 else if k < c₄ - m then 8 else 9)
 else (if k < d11 then 10 else 11)
private lemma idxVFn_spec {m N c₁ c₂ c₃ c₄ d01 d00 d10 d11 k:ℕ}
 (hm:3 ≤ m) (_h01l:0 ≤ d01) (h01h:d01 ≤ c₁) (hc12:c₁+2*m ≤ c₂)
 (hc20:c₂ ≤ d00) (h00h:d00+2*m ≤ c₃) (hc30:c₃ ≤ d10) (h10h:d10+2*m ≤ c₄)
 (hc41:c₄ ≤ d11) (_hd11:d11 ≤ N) (hk:k < N):
 (idxVFn m c₁ c₂ c₃ c₄ d01 d00 d10 d11 k=0 ↔ 0 ≤ k ∧ k < d01) ∧
 (idxVFn m c₁ c₂ c₃ c₄ d01 d00 d10 d11 k=1 ↔ d01 ≤ k ∧ k < c₁) ∧
 (idxVFn m c₁ c₂ c₃ c₄ d01 d00 d10 d11 k=3 ↔ c₁+m ≤ k ∧ k < c₂ - m) ∧
 (idxVFn m c₁ c₂ c₃ c₄ d01 d00 d10 d11 k=4 ↔ c₂ ≤ k ∧ k < d00) ∧
 (idxVFn m c₁ c₂ c₃ c₄ d01 d00 d10 d11 k=5 ↔ d00 ≤ k ∧ k < c₃ - m) ∧
 (idxVFn m c₁ c₂ c₃ c₄ d01 d00 d10 d11 k=6 ↔ c₃ - m ≤ k ∧ k < c₃) ∧
 (idxVFn m c₁ c₂ c₃ c₄ d01 d00 d10 d11 k=7 ↔ c₃ ≤ k ∧ k < d10) ∧
 (idxVFn m c₁ c₂ c₃ c₄ d01 d00 d10 d11 k=8 ↔ d10 ≤ k ∧ k < c₄ - m) ∧
 (idxVFn m c₁ c₂ c₃ c₄ d01 d00 d10 d11 k=9 ↔ c₄ - m ≤ k ∧ k < c₄) ∧
 (idxVFn m c₁ c₂ c₃ c₄ d01 d00 d10 d11 k=10 ↔ c₄ ≤ k ∧ k < d11) ∧
 (idxVFn m c₁ c₂ c₃ c₄ d01 d00 d10 d11 k=11 ↔ d11 ≤ k ∧ k < N):=by
 dsimp[idxVFn];split_ifs <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> constructor <;>
  first | (intro _;rfl) | (intro _;exact ⟨by omega,by omega⟩) | (intro hh;exfalso;first | exact absurd hh (by decide) | omega)
end
section
open Finset (mem_filter mem_sdiff mem_union mem_inter mem_image mem_biUnion mem_Icc mem_univ card_le_card card_filter_le card_sdiff_of_subset card_union_le card_union_of_disjoint card_image_of_injOn card_biUnion_le card_pos card_le_one disjoint_left filter_subset filter_subset_filter sdiff_subset union_subset inter_subset_inter_left sum_le_sum sum_le_sum_of_subset_of_nonneg sum_congr sum_const sum_nonneg sum_comm sum_add_distrib sum_mul mul_sum sum_filter sum_union_inter exists_subset_card_eq)
open Nat (cast_add cast_mul cast_sub cast_nonneg cast_zero cast_pow cast_sum div_mul_le_self zero_le pow_pos le_of_not_lt le_zero succ_pos coprime_mul_iff_right sqrt_pos mod_lt cast_ne_zero sub_eq_of_eq_add)
open List (getElem?_map all_eq_true mem_of_getElem? zipWith)
lemma y0 {a b c:R} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
lemma y1 {a b c:R} (ha:0<=a) (hb:0<b) (h:b<=c):a/c<=a/b:=div_le_div_of_nonneg_left ha hb h
lemma y2 {a b c:R} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma y3 {a b c:R} (h:b<=c) (ha:0<=a):a*b<=a*c:=mul_le_mul_of_nonneg_left h ha
abbrev y4:=Mask4
abbrev y5:=GoodEvenBij
noncomputable abbrev y6:=gridNbr3
lemma k0 {c N r:ℕ} {U_c:R} (M:y4) (d:0 < c) (e:c<=N)
   (hU:0<=U_c) (hr:(c4 M:R)/30*(N:R)<=(r:R)/S3*U_c) :
   (c4 M:R)<=((cdiv (30*r) c:ℕ):R)/S3*U_c:=by
 have hS3:(0:R) < S3:=(by norm_num [S3]);have h:(0:R) < N:=by exact_mod_cast lt_of_lt_of_le d e
 have hNlo0:(0:R) < c:=(by exact_mod_cast d);have hcd:=cdiv_ge (a:=30*r) d
 calc (c4 M:R)=(30:R)/N*((c4 M:R)/30*N):=by field_simp [h.ne']
   _<=(30:R)/c*((r:R)/S3*U_c):=by gcongr
   _=(((30*r:ℕ):R)/c)/S3*U_c:=by rw [cast_mul];ring
   _<=_:=by gcongr
lemma k3 {c N r:ℕ} {U_c:R} (D:y4) (d:0 < c) (h:c<=N)
   (hU:0<=U_c) (hr:(c4 D:R)/30*(N:R)<=(r:R)/S3*U_c) :
   (1:R)<=((cdiv (30*r) (c4 D*c):ℕ):R)/S3*U_c:=by
 have hS3:(0:R) < S3:=(by norm_num [S3]);have i:(0:R) < c4 D:=by exact_mod_cast c4_pos D
 have e:(0:R) < c:=(by exact_mod_cast d);have j:(1:R)<=30/((c4 D:R)*c)*((c4 D:R)/30*N):=by
   rw [show 30/((c4 D:R)*c)*((c4 D:R)/30*N)=(N:R)/c by field_simp [i.ne',e.ne']];exact (one_le_div e).mpr (by exact_mod_cast h)
 have hcd:=cdiv_ge (a:=30*r) (Nat.mul_pos (c4_pos D) d)
 calc (1:R)<=30/((c4 D:R)*c)*((r:R)/S3*U_c):=j.trans (by gcongr)
   _=(((30*r:ℕ):R)/((c4 D*c:ℕ):R))/S3*U_c:=by rw [cast_mul,cast_mul];ring
   _<=_:=by gcongr
lemma k4 (m n a b c:ℕ) (hab:a<=b) (hbc:b<=c) :
   U_slice m n a c=U_slice m n a b ∪ U_slice m n b c/\Disjoint (U_slice m n a b) (U_slice m n b c):=by
 refine ⟨?_,disjoint_left.mpr fun u i e=>by have:=(mem_filter.mp i).2;have:=(mem_filter.mp e).2;omega⟩
 ext u;simp only [U_slice,mem_union,mem_filter];exact ⟨fun ⟨d,i,e⟩=>by by_cases h:colIdx u < b;exact .inl ⟨d,i,h⟩;exact .inr ⟨d,by omega,e⟩,
   fun h=>by rcases h with ⟨d,i,e⟩ | ⟨d,i,e⟩ <;> exact ⟨d,by omega,by omega⟩⟩
lemma k5 (m n a b c:ℕ) (hab:a<=b) (hbc:b<=c) :
   V_slice m n a c=V_slice m n a b ∪ V_slice m n b c/\Disjoint (V_slice m n a b) (V_slice m n b c):=by
 refine ⟨?_,disjoint_left.mpr fun v e d=>by have:=(mem_filter.mp e).2;have:=(mem_filter.mp d).2;omega⟩
 ext v;simp only [V_slice,mem_union,mem_filter];exact ⟨fun ⟨i,e,d⟩=>by by_cases h:colIdx v < b;exact .inl ⟨i,e,h⟩;exact .inr ⟨i,by omega,d⟩,
   fun h=>by rcases h with ⟨i,e,d⟩ | ⟨i,e,d⟩ <;> exact ⟨i,by omega,by omega⟩⟩
lemma k6 {m n a b:ℕ} (d:0 < m) (e:a<=b - m) (c:m<=b) (j:b<=m*n) :
   U_slice m n a b=U_slice m n a (b - m) ∪ U_slice m n (b - m) b /\
     Disjoint (U_slice m n a (b - m)) (U_slice m n (b - m) b) /\
     (U_slice m n (b - m) b).card<=m/2+1:=by
 obtain ⟨k,i⟩:=k4 m n a (b - m) b e (Nat.sub_le b m);have h:=card_U_slice_le_half_add d (Nat.sub_le b m) j;rw [Nat.sub_sub_self c] at h;exact ⟨k,i,h⟩
lemma k7 {N:ℕ} {D:y4} {e:ℕ} :
   e ∈ parityClass4 N false D<->e ∈ evenLabels N/\maskOf4 e=D:=by
 simp only [parityClass4,mem_filter,mem_Icc,Bool.and_eq_true,beq_iff_eq,mem_evenLabels];tauto
lemma k8 {N c d:ℕ} {val:R} (i:0 < d) (hN:0 < N)
   (h1:2*val*(d:R)<=(c:R)*(N:R)) :
   val<=((cdiv (c*S3) d:ℕ):R)/S3*((N:R)/2):=by
 have h:(0:R) < S3:=(by norm_num [S3]);have e:(0:R) < d:=by exact_mod_cast i
 have hcd:=cdiv_ge (a:=c*S3) i
 calc val<=((c:R)/d)*((N:R)/2):=by
       rw [show ((c:R)/d)*((N:R)/2)=(c*N)/(2*d) by ring,le_div_iff₀ (by positivity)];linarith
   _=(((c*S3:ℕ):R)/d)/S3*((N:R)/2):=by rw [cast_mul];field_simp [h.ne',e.ne']
   _<=_:=by gcongr
set_option maxHeartbeats 400000 in
private noncomputable def k9_box : PLift (
  ∀ {m n W:ℕ} (_hm:3<=m) (_hmn:m<=n)
   (_hN:25000<=m*n) (_hWN:10*W<=m*n) (_hm2W:m+2<=W)
   (_hEw:W<=(E_wild4 (m*n)).card) (_hEhi:m+3<=(E_wild4_hi (m*n)).card),
  Nonempty (y5 m n W)) :=
  ⟨fun {m n W} hm hmn hN hWN hm2W hEw hEhi => by
 set N:=m*n;have hm0:0 < m:=by omega
 have hmsq:m*m<=N:=Nat.mul_le_mul_left m hmn;obtain ⟨E_hi0,hEhi0_sub,h10⟩ :=
   exists_subset_card_eq (by omega:m+2<=(E_wild4_hi N).card)
 have hEhi0_w:E_hi0 ⊆ E_wild4 N:=hEhi0_sub.trans (E_wild4_hi_subset (by omega));have hrem_card:W - (m+2)<=(E_wild4 N \ E_hi0).card:=by
   rw [card_sdiff_of_subset hEhi0_w,h10];omega
 obtain ⟨E_rest,hErest_sub,hErest_card⟩:=exists_subset_card_eq hrem_card;set u:=E_hi0 ∪ E_rest;have B:u ⊆ E_wild4 N:=union_subset hEhi0_w (hErest_sub.trans sdiff_subset);have hdisj_er:Disjoint E_hi0 E_rest :=
   disjoint_left.mpr fun _ H F=>(mem_sdiff.mp (hErest_sub F)).2 H
 have I:u.card=W:=by
   rw [card_union_of_disjoint hdisj_er,h10,hErest_card];omega
 let E7:y4->Finset ℕ:=fun D=>(E'_class4 N u D).filter (fun e=>7 ∣ e)
 let K:y4->Finset ℕ:=fun D=>(E'_class4 N u D).filter (fun e=>¬ 7 ∣ e)
 have hE7_eq:∀ D,E7 D=(parityClass4 N false D).filter (fun e=>7 ∣ e):=by
   intro D;ext e;simp only [E7,E'_class4,mem_filter];split_ifs with hD
   . rw [mem_sdiff];constructor
     . rintro ⟨⟨heP,_⟩,he7⟩;exact ⟨heP,he7⟩
     . rintro ⟨heP,he7⟩;exact ⟨⟨heP,fun hEs=>seven_not_dvd_of_E_wild4 hN (B hEs) he7⟩,he7⟩
   . exact Iff.rfl
 have w:∀ D,(E'_class4 N u D).card=(E7 D).card+(K D).card:=fun D=>by
   rw [← Finset.card_filter_add_card_filter_not (p:=fun e=>7 ∣ e)]
 have G:∀ D:y4,m/2+2<=(E7 D).card:=fun D=>by
   rw [hE7_eq D];have hcrt:=(abs_le.mp (crt_div_class_card4 N 7 (by norm_num) (by decide) false D)).1
   have:(1:ℝ)<=c4 D:=by exact_mod_cast c4_pos D
   have:(c4 D:ℝ)<=8:=by exact_mod_cast c4_le_8 D
   have:(m:ℝ)*m<=N:=by exact_mod_cast hmsq
   have:(25000:ℝ)<=N:=by exact_mod_cast hN
   have:((m/2:ℕ):ℝ)<=(m:ℝ)/2:=by rw [le_div_iff₀ (by norm_num)];exact_mod_cast div_mul_le_self m 2
   have H:(N:ℝ)/210 - 1<=(c4 D:ℝ)/30*N/7 - c4 D:=(by nlinarith);have F:(m:ℝ)/2+2<=(N:ℝ)/210 - 1:=by nlinarith
   exact_mod_cast (show ((m/2+2:ℕ):ℝ)<=(((parityClass4 N false D).filter (fun e=>7 ∣ e)).card:ℝ) by push_cast;linarith)
 have J:∀ D:y4,m+2<=(K D).card:=fun D=>by
   have hcrt1:=(abs_le.mp (crt_div_class_card4 N 1 (by norm_num) (by norm_num) false D)).1;have hfilt1:(parityClass4 N false D).filter (fun x=>1 ∣ x)=parityClass4 N false D:=by ext x;simp
   rw [hfilt1,show (c4 D:ℝ)/30*N/((1:ℕ):ℝ)=c4 D/30*N by norm_num] at hcrt1;have hcrt7:=(abs_le.mp (crt_div_class_card4 N 7 (by norm_num) (by decide) false D)).2;have hE7r:((E7 D).card:ℝ)<=c4 D/30*N/7+c4 D:=by rw [hE7_eq D];linarith
   have hE'_lb:(c4 D:ℝ)/30*N - c4 D - (if D=(false,false) then (W:ℝ) else 0)<=((E'_class4 N u D).card:ℝ):=by
     dsimp [E'_class4];split_ifs with hD
     . have hsub:u ⊆ parityClass4 N false D:=hD ▸ B.trans (E_wild4_subset hN);rw [card_sdiff_of_subset hsub,cast_sub (card_le_card hsub),I];linarith
     . linarith
   have hEn7_r:((K D).card:ℝ)=((E'_class4 N u D).card:ℝ) - (E7 D).card:=by
     have:=w D;exact_mod_cast (by omega:((K D).card:ℤ)=(E'_class4 N u D).card - (E7 D).card)
   have:(10:ℝ)*W<=N:=by exact_mod_cast hWN
   have:(m:ℝ)*m<=N:=by exact_mod_cast hmsq
   have:(25000:ℝ)<=N:=by exact_mod_cast hN
   have hlin:(m:ℝ)+2<=(K D).card:=by
     by_cases hD0:D=(false,false)
     . rw [hD0] at hEn7_r hE'_lb hE7r ⊢;have hc0:c4 (false,false)=8:=rfl;rw [hc0] at hE'_lb hE7r;norm_num at hE'_lb hE7r;nlinarith
     . have:(1:ℝ)<=c4 D:=by exact_mod_cast c4_pos D
       have:(c4 D:ℝ)<=8:=by exact_mod_cast c4_le_8 D
       rw [if_neg hD0] at hE'_lb;have h35:(N:ℝ)/35 - 16<=6*((c4 D:ℝ)/210*N) - 2*c4 D:=by nlinarith
       have h6:(c4 D:ℝ)/30*N - c4 D - (c4 D/30*N/7+c4 D)=6*((c4 D:ℝ)/210*N) - 2*c4 D:=by ring
       have:(m:ℝ)+2<=N/35 - 16:=by nlinarith
       linarith
   exact_mod_cast (show ((m+2:ℕ):ℝ)<=(K D).card by push_cast;exact hlin)
 have A:=E'_class4_sum_card hN B I;rw [Fintype.sum_prod_type] at A;simp only [Fintype.sum_bool] at A;have L:(V_set m n).card=N/2:=card_V_set m n;let S:=(E'_class4 N u (false,true)).card;let s00:=(E'_class4 N u (false,false)).card;let s10:=(E'_class4 N u (true,false)).card;let s11:=(E'_class4 N u (true,true)).card;have hs01_sp:S=(E7 (false,true)).card+(K (false,true)).card:=w (false,true);have hs00_sp:s00=(E7 (false,false)).card+(K (false,false)).card:=w (false,false);have hs10_sp:s10=(E7 (true,false)).card+(K (true,false)).card:=w (true,false);have hs11_sp:s11=(E7 (true,true)).card+(K (true,true)).card:=w (true,true);have hs01_pos:0 < S:=by have:=G (false,true);omega
 have hs00_pos:0 < s00:=(by have:=G (false,false);omega);have hs10_pos:0 < s10:=by have:=G (true,false);omega
 obtain ⟨c₁,hc₁_le,hc₁_card⟩:=exists_col_cut m n S (by omega:S<=(V_set m n).card);obtain ⟨c₂,hc₂_le,hc₂_card⟩:=exists_col_cut m n (S+W) (by omega:S+W<=(V_set m n).card);obtain ⟨c₃,hc₃_le,hc₃_card⟩:=exists_col_cut m n (S+W+s00) (by omega:S+W+s00<=(V_set m n).card);obtain ⟨c₄,hc₄_le,hc₄_card⟩:=exists_col_cut m n (S+W+s00+s10) (by omega:S+W+s00+s10<=(V_set m n).card);have hc_mono:c₁<=c₂/\c₂<=c₃/\c₃<=c₄:=by
   refine ⟨?_,?_,?_⟩ <;> by_contra hlt <;> push Not at hlt
   . have:=card_le_card (V_lt_mono (m:=m) (n:=n) hlt.le);omega
   . have:=card_le_card (V_lt_mono (m:=m) (n:=n) hlt.le);omega
   . have:=card_le_card (V_lt_mono (m:=m) (n:=n) hlt.le);omega
 rcases hc_mono with ⟨hc₁₂,hc₂₃,hc₃₄⟩;have hcN_Vlt:(V_lt m n N).card=N/2:=by
   have:V_lt m n N=V_set m n:=by
     ext p;simp only [V_lt,mem_filter,and_iff_left_iff_imp];exact fun _=>colIdx_lt p
   rw [this,L]
 have hV0_zero:(V_lt m n 0).card=0:=(by simp [V_lt]);have q:∀ a b,a<=b->b<=N->(V_slice m n a b).card=(V_lt m n b).card - (V_lt m n a).card:=fun a b hab _=>by
   rw [V_slice_eq_sdiff,card_sdiff_of_subset (V_lt_mono hab)]
 have hV01_c:(V_slice m n 0 c₁).card=S:=(by rw [q 0 c₁ (zero_le _) hc₁_le,hV0_zero,hc₁_card,Nat.sub_zero]);have hVs_c:(V_slice m n c₁ c₂).card=W:=by rw [q c₁ c₂ hc₁₂ hc₂_le,hc₁_card,hc₂_card];exact Nat.add_sub_cancel_left _ _
 have hV00_c:(V_slice m n c₂ c₃).card=s00:=(by rw [q c₂ c₃ hc₂₃ hc₃_le,hc₂_card,hc₃_card];exact Nat.add_sub_cancel_left _ _);have hV10_c:(V_slice m n c₃ c₄).card=s10:=by rw [q c₃ c₄ hc₃₄ hc₄_le,hc₃_card,hc₄_card];exact Nat.add_sub_cancel_left _ _
 have hV11_c:(V_slice m n c₄ N).card=s11:=by
   rw [q c₄ N hc₄_le le_rfl,hc₄_card,hcN_Vlt,← A];exact sub_eq_of_eq_add (by dsimp only [S,s00,s10,s11];ring)
 have h01_le_v:(E7 (false,true)).card<=(V_set m n).card:=(by linarith only [w (false,true),A,L]);have h00_le_v:S+W+(E7 (false,false)).card<=(V_set m n).card:=by linarith only [w (false,false),A,L]
 have h10_le_v:S+W+s00+(E7 (true,false)).card<=(V_set m n).card:=(by linarith only [w (true,false),A,L]);have h11_le_v:S+W+s00+s10+(E7 (true,true)).card<=(V_set m n).card:=by linarith only [w (true,true),A,L]
 obtain ⟨h8,hd01_le,Z⟩:=exists_col_cut m n (E7 (false,true)).card h01_le_v;obtain ⟨h9,hd00_le,T⟩:=exists_col_cut m n (S+W+(E7 (false,false)).card) h00_le_v;obtain ⟨h5,hd10_le,U⟩:=exists_col_cut m n (S+W+s00+(E7 (true,false)).card) h10_le_v;obtain ⟨v1,hd11_le,hd11_c⟩:=exists_col_cut m n (S+W+s00+s10+(E7 (true,true)).card) h11_le_v;have hd_rng:(0<=h8/\h8<=c₁)/\(c₂<=h9/\h9<=c₃)/\(c₃<=h5/\h5<=c₄)/\(c₄<=v1/\v1<=N):=by
   have mono:∀ a b,(V_lt m n a).card < (V_lt m n b).card->a<=b:=fun a b hlt=>by
     by_contra hba;push Not at hba
     have:=card_le_card (V_lt_mono (m:=m) (n:=n) hba.le);linarith only [hlt,this]
   have h01_l:=Nat.lt_of_lt_of_le (succ_pos _) (J (false,true));have h00_7:=Nat.lt_of_lt_of_le (succ_pos _) (G (false,false));have h00_n:=Nat.lt_of_lt_of_le (succ_pos _) (J (false,false));have h10_7:=Nat.lt_of_lt_of_le (succ_pos _) (G (true,false));have h10_n:=Nat.lt_of_lt_of_le (succ_pos _) (J (true,false));have h11_7:=Nat.lt_of_lt_of_le (succ_pos _) (G (true,true));exact ⟨⟨zero_le _,mono h8 c₁ (by linarith only [Z,hc₁_card,hs01_sp,h01_l])⟩,
     ⟨mono c₂ h9 (by linarith only [hc₂_card,T,h00_7]),mono h9 c₃ (by linarith only [T,hc₃_card,hs00_sp,h00_n])⟩,
     ⟨mono c₃ h5 (by linarith only [hc₃_card,U,h10_7]),mono h5 c₄ (by linarith only [U,hc₄_card,hs10_sp,h10_n])⟩,
     ⟨mono c₄ v1 (by linarith only [hc₄_card,hd11_c,h11_7]),hd11_le⟩⟩
 rcases hd_rng with ⟨⟨_,Z₁⟩,⟨hc₂_d00,T₃⟩,⟨hc₃_d10,U₄⟩,⟨hc₄_d11,hd11_N⟩⟩;have hgap1:∀ a b,a<=b->b<=N->m/2+2<=(V_slice m n a b).card->a+m<=b:=fun a b hab hb hle=>by
   have E:=card_V_slice_le_half_add hm0 hab hb;omega
 have hgap2:∀ a b,a<=b->b<=N->m+2<=(V_slice m n a b).card->a+2*m<=b:=fun a b hab hb hle=>by
   have E:=card_V_slice_le_half_add hm0 hab hb;omega
 have hc₁_safe:c₁+2*m<=c₂:=hgap2 c₁ c₂ hc₁₂ hc₂_le (hVs_c ▸ hm2W);have h01_7c:(V_slice m n 0 h8).card=(E7 (false,true)).card:=by
   rw [q 0 h8 (zero_le _) hd01_le,hV0_zero,Z,Nat.sub_zero]
 have h01_n7c:(V_slice m n h8 c₁).card=(K (false,true)).card:=by
   rw [q h8 c₁ Z₁ hc₁_le,Z,hc₁_card,hs01_sp,Nat.add_sub_cancel_left]
 have h00_7c:(V_slice m n c₂ h9).card=(E7 (false,false)).card:=by
   rw [q c₂ h9 hc₂_d00 hd00_le,T,hc₂_card,Nat.add_sub_cancel_left]
 have h00_n7c:(V_slice m n h9 c₃).card=(K (false,false)).card:=by
   rw [q h9 c₃ T₃ hc₃_le,T,hc₃_card,hs00_sp,← add_assoc,Nat.add_sub_cancel_left]
 have h10_7c:(V_slice m n c₃ h5).card=(E7 (true,false)).card:=by
   rw [q c₃ h5 hc₃_d10 hd10_le,U,hc₃_card,Nat.add_sub_cancel_left]
 have h10_n7c:(V_slice m n h5 c₄).card=(K (true,false)).card:=by
   rw [q h5 c₄ U₄ hc₄_le,U,hc₄_card,hs10_sp,← add_assoc,Nat.add_sub_cancel_left]
 have h11_7c:(V_slice m n c₄ v1).card=(E7 (true,true)).card:=by
   rw [q c₄ v1 hc₄_d11 hd11_le,hd11_c,hc₄_card,Nat.add_sub_cancel_left]
 have h11_n7c:(V_slice m n v1 N).card=(K (true,true)).card:=by
   rw [q v1 N hd11_N le_rfl,hd11_c,hcN_Vlt,← A];exact sub_eq_of_eq_add (by dsimp only [S,s00,s10];rw [w (true,true)];ring)
 have hm_half_le:m/2+2<=m+2:=(by omega);have h01_lo:m<=h8:=by
   have h:=hgap1 0 h8 (zero_le _) hd01_le (h01_7c ▸ G (false,true));omega
 have h01_hi:h8+m<=c₁:=hgap1 h8 c₁ Z₁ hc₁_le (h01_n7c ▸ hm_half_le.trans (J (false,true)));have h00_lo:c₂+m<=h9:=hgap1 c₂ h9 hc₂_d00 hd00_le (h00_7c ▸ G (false,false));have h00_hi:h9+2*m<=c₃:=hgap2 h9 c₃ T₃ hc₃_le (h00_n7c ▸ J (false,false));have h10_lo:c₃+m<=h5:=hgap1 c₃ h5 hc₃_d10 hd10_le (h10_7c ▸ G (true,false));have h10_hi:h5+2*m<=c₄:=hgap2 h5 c₄ U₄ hc₄_le (h10_n7c ▸ J (true,false));have h11_lo:c₄+m<=v1:=hgap1 c₄ v1 hc₄_d11 hd11_le (h11_7c ▸ G (true,true));have h11_hi:v1+m<=N:=hgap1 v1 N hd11_N le_rfl (h11_n7c ▸ hm_half_le.trans (J (true,true)));let v3:=V_slice m n c₁ (c₁+m) ∪ V_slice m n (c₂ - m) c₂;let V_in:=V_slice m n (c₁+m) (c₂ - m);have hVbd_sub:v3 ⊆ V_slice m n c₁ c₂:=union_subset
   (fun v E=>by rcases mem_filter.mp E with ⟨hV,H,F⟩;exact mem_filter.mpr ⟨hV,H,by omega⟩)
   (fun v E=>by rcases mem_filter.mp E with ⟨hV,H,F⟩;exact mem_filter.mpr ⟨hV,by omega,F⟩)
 have hVbd_card:v3.card<=m+2:=by
   have H:=card_V_slice_le_half_add hm0 (by omega:c₁<=c₁+m) (by omega:c₁+m<=N);have F:=card_V_slice_le_half_add hm0 (by omega:c₂ - m<=c₂) (by omega:c₂<=N);rw [Nat.add_sub_cancel_left] at H;rw [Nat.sub_sub_self (by linarith only [hc₁_safe])] at F;have h3:=(card_union_le (V_slice m n c₁ (c₁+m)) (V_slice m n (c₂ - m) c₂)).trans (add_le_add H F);change v3.card<=m/2+1+(m/2+1) at h3;omega
 obtain ⟨E_bd,hEbd_sub,hEbd_card⟩:=exists_subset_card_eq (hVbd_card.trans h10.symm.le);have y:E_bd ⊆ u:=hEbd_sub.trans (Finset.subset_union_left);have hEbd_hi:E_bd ⊆ E_wild4_hi N:=hEbd_sub.trans hEhi0_sub;let E_in:=u \ E_bd;have v2:V_slice m n c₁ c₂=v3 ∪ V_in:=by
   ext v;simp only [v3,V_in,V_slice,mem_union,mem_filter];constructor
   . rintro ⟨hV,H,F⟩;by_cases ha:colIdx v < c₁+m
     . exact Or.inl (Or.inl ⟨hV,H,ha⟩)
     . by_cases hb:colIdx v < c₂ - m
       . exact Or.inr ⟨hV,le_of_not_lt ha,hb⟩
       . exact Or.inl (Or.inr ⟨hV,le_of_not_lt hb,F⟩)
   . rintro ((⟨hV,H,F⟩ | ⟨hV,H,F⟩) | ⟨hV,H,F⟩) <;> exact ⟨hV,by omega,by omega⟩
 have hVbd_disj:Disjoint v3 V_in:=disjoint_left.mpr fun v H F=>by
   rcases mem_union.mp H with E | E <;> have:=(mem_filter.mp E).2 <;>
     have:=(mem_filter.mp F).2 <;> omega
 have hVin_card:V_in.card=E_in.card:=by
   have hw:=hVs_c;rw [v2,card_union_of_disjoint hVbd_disj] at hw;dsimp only [E_in];rw [card_sdiff_of_subset y,I,hEbd_card];exact (sub_eq_of_eq_add (hw.symm.trans (add_comm _ _))).symm
 let V_mid00:=V_slice m n h9 (c₃ - m);let V_r00:=V_slice m n (c₃ - m) c₃;let V_mid10:=V_slice m n h5 (c₄ - m);let V_r10:=V_slice m n (c₄ - m) c₄;have hmid_fn:∀ (D:y4) {d c:ℕ},d+2*m<=c->c<=N->(V_slice m n d c).card=(K D).card ->
     ∃ R ⊆ K D,R.card=(V_slice m n (c - m) c).card /\
       (∀ r ∈ R,∀ e ∈ K D \ R,W_Q r<=W_Q e) /\
       (V_slice m n d (c - m)).card=(K D \ R).card:=fun D {d c} hm_d hcN hc_eq=>by
   have hsub:V_slice m n (c - m) c ⊆ V_slice m n d c:=fun v E=>by
     rcases mem_filter.mp E with ⟨hV,H,F⟩;exact mem_filter.mpr ⟨hV,by omega,F⟩
   obtain ⟨R,hR_sub,hR_card,hR_ord⟩:=exists_smallest_k_le W_Q (V_slice m n (c - m) c).card ((card_le_card hsub).trans hc_eq.le);obtain ⟨hpart,hdisj⟩:=k5 m n d (c - m) c (by omega) (Nat.sub_le c m);have hwc:=hc_eq;rw [hpart,card_union_of_disjoint hdisj] at hwc;exact ⟨R,hR_sub,hR_card,hR_ord,by rw [card_sdiff_of_subset hR_sub,hR_card];exact (sub_eq_of_eq_add hwc.symm).symm⟩
 obtain ⟨R00,hR00_sub,hR00_card,hR00_ord,hVmid00_c⟩:=hmid_fn (false,false) h00_hi hc₃_le h00_n7c;let E_mid00:=K (false,false) \ R00;obtain ⟨R10,hR10_sub,hR10_card,hR10_ord,hVmid10_c⟩:=hmid_fn (true,false) h10_hi hc₄_le h10_n7c;let E_mid10:=K (true,false) \ R10;let idxV:Fin m × Fin n->Fin 12:=fun v=>idxVFn m c₁ c₂ c₃ c₄ h8 h9 h5 v1 (colIdx v)
 let idxE:ℕ->Fin 12:=fun e =>
   if e ∈ E_bd then 2 else if e ∈ u then 3 else
   match maskOf4 e with
   | (false,true)=>if 7 ∣ e then 0 else 1
   | (false,false)=>if 7 ∣ e then 4 else if e ∈ R00 then 6 else 5
   | (true,false)=>if 7 ∣ e then 7 else if e ∈ R10 then 9 else 8
   | (true,true)=>if 7 ∣ e then 10 else 11
 let P:Fin 12->Finset (Fin m × Fin n):=fun i=>(V_set m n).filter (fun v=>idxV v=i)
 let Q:Fin 12->Finset ℕ:=fun i=>(evenLabels N).filter (fun e=>idxE e=i)
 have hPU:V_set m n=Finset.univ.biUnion P:=(by ext v;simp [P]);have hQU:evenLabels N=Finset.univ.biUnion Q:=by ext e;simp [Q]
 have hPd:∀ i j,i≠j->Disjoint (P i) (P j):=fun i j hij =>
   disjoint_left.mpr fun _ H F=>hij ((mem_filter.mp H).2.symm.trans (mem_filter.mp F).2)
 have hQd:∀ i j,i≠j->Disjoint (Q i) (Q j):=fun i j hij =>
   disjoint_left.mpr fun _ H F=>hij ((mem_filter.mp H).2.symm.trans (mem_filter.mp F).2)
 have k:∀ i a b (hi:∀ v ∈ V_set m n,idxV v=i<->a<=colIdx v/\colIdx v < b),
     P i=V_slice m n a b:=fun i a b hi=>by
   ext v;simp only [P,V_slice,mem_filter];exact ⟨fun ⟨E,Y⟩=>⟨E,(hi v E).mp Y⟩,fun ⟨E,hr⟩=>⟨E,(hi v E).mpr hr⟩⟩
 have hvs:=fun v=>idxVFn_spec hm (zero_le h8) Z₁ hc₁_safe hc₂_d00 h00_hi hc₃_d10 h10_hi hc₄_d11 hd11_N (colIdx_lt v)
 have hP0:P 0=V_slice m n 0 h8:=k 0 0 h8 fun v _=>(hvs v).1
 have hP1:P 1=V_slice m n h8 c₁:=k 1 h8 c₁ fun v _=>(hvs v).2.1
 have hP2:P 2=v3:=by
   ext v;simp only [P,v3,V_slice,mem_filter,mem_union];constructor
   . rintro ⟨E,Y⟩;dsimp [idxV,idxVFn] at Y;by_cases H:colIdx v < c₁;· rw [if_pos H] at Y;split_ifs at Y <;> cases Y
     rw [if_neg H] at Y;by_cases F:colIdx v < c₂
     . rw [if_pos F] at Y;by_cases h3:colIdx v < c₁+m\/c₂ - m<=colIdx v
       . rcases h3 with ha | hb;exact Or.inl ⟨E,le_of_not_lt H,ha⟩;exact Or.inr ⟨E,hb,F⟩
       . rw [if_neg h3] at Y;cases Y
     rw [if_neg F] at Y;by_cases h3:colIdx v < c₃;· rw [if_pos h3] at Y;split_ifs at Y <;> cases Y
     rw [if_neg h3] at Y;by_cases h4:colIdx v < c₄ <;> [rw [if_pos h4] at Y;rw [if_neg h4] at Y] <;> split_ifs at Y <;> cases Y
   . rintro (⟨E,H,F⟩ | ⟨E,H,F⟩) <;> refine ⟨E,?_⟩ <;> dsimp [idxV,idxVFn]
     . rw [if_neg (by omega),if_pos (by omega),if_pos (Or.inl F)]
     . rw [if_neg (by omega),if_pos F,if_pos (Or.inr H)]
 have hP3:P 3=V_in:=k 3 (c₁+m) (c₂ - m) fun v _=>(hvs v).2.2.1
 have hP4:P 4=V_slice m n c₂ h9:=k 4 c₂ h9 fun v _=>(hvs v).2.2.2.1
 have hP5:P 5=V_mid00:=k 5 h9 (c₃ - m) fun v _=>(hvs v).2.2.2.2.1
 have hP6:P 6=V_r00:=k 6 (c₃ - m) c₃ fun v _=>(hvs v).2.2.2.2.2.1
 have hP7:P 7=V_slice m n c₃ h5:=k 7 c₃ h5 fun v _=>(hvs v).2.2.2.2.2.2.1
 have hP8:P 8=V_mid10:=k 8 h5 (c₄ - m) fun v _=>(hvs v).2.2.2.2.2.2.2.1
 have hP9:P 9=V_r10:=k 9 (c₄ - m) c₄ fun v _=>(hvs v).2.2.2.2.2.2.2.2.1
 have hP10:P 10=V_slice m n c₄ v1:=k 10 c₄ v1 fun v _=>(hvs v).2.2.2.2.2.2.2.2.2.1
 have hP11:P 11=V_slice m n v1 N:=k 11 v1 N fun v _=>(hvs v).2.2.2.2.2.2.2.2.2.2
 have hEs_ev:∀ {e},e ∈ u->e ∈ evenLabels N:=fun {e} h=>by
   have hsub:=mem_filter.mp (E_wild4_subset hN (B h));have h3:=hsub.2;simp only [Bool.and_eq_true,beq_iff_eq] at h3;exact mem_evenLabels.mpr ⟨(mem_Icc.mp hsub.1).1,(mem_Icc.mp hsub.1).2,h3.1⟩
 have hEs_notD:∀ {D e},D≠(false,false)->e ∈ u->maskOf4 e=D->False:=fun hD he hm=>by
   have h3:=(mem_filter.mp (E_wild4_subset hN (B he))).2;simp only [Bool.and_eq_true,beq_iff_eq] at h3;exact hD (hm.symm.trans h3.2)
 have hmem_E':∀ {D e},e ∈ E'_class4 N u D<->e ∈ evenLabels N/\e ∉ u/\maskOf4 e=D:=by
   intro D e;dsimp [E'_class4];split_ifs with hD
   . rw [mem_sdiff,k7];exact ⟨fun ⟨⟨he,hm⟩,hn⟩=>⟨he,hn,hm⟩,fun ⟨he,hn,hm⟩=>⟨⟨he,hm⟩,hn⟩⟩
   . rw [k7];exact ⟨fun ⟨he,hm⟩=>⟨he,fun hS=>hEs_notD hD hS hm,hm⟩,fun ⟨he,_,hm⟩=>⟨he,hm⟩⟩
 let Qtgt:Fin 12->Finset ℕ:=fun i=>match i with
   | 0=>E7 (false,true) | 1=>K (false,true) | 2=>E_bd | 3=>E_in
   | 4=>E7 (false,false) | 5=>E_mid00 | 6=>R00
   | 7=>E7 (true,false) | 8=>E_mid10 | 9=>R10
   | 10=>E7 (true,true) | 11=>K (true,true)
 have hQtgt_sub:∀ i,Qtgt i ⊆ Q i:=fun i e he=>mem_filter.mpr (by
   fin_cases i <;> dsimp only [Qtgt,Q,E7,K,E_in,E_mid00,E_mid10,idxE] at he ⊢ <;> first
   | exact ⟨hEs_ev (y he),by rw [if_pos he];rfl⟩
   | (rcases mem_sdiff.mp he with ⟨hs,nb⟩;exact ⟨hEs_ev hs,by rw [if_neg nb,if_pos hs];rfl⟩)
   | (rcases mem_sdiff.mp he with ⟨H,nr⟩;rcases mem_filter.mp H with ⟨F,h7⟩
      obtain ⟨hev,hns,hm⟩:=hmem_E'.mp F;exact ⟨hev,by rw [if_neg (fun h=>hns (y h)),if_neg hns,hm];simp [h7,nr]⟩)
   | (rcases mem_filter.mp (hR00_sub he) with ⟨F,h7⟩;obtain ⟨hev,hns,hm⟩:=hmem_E'.mp F
      exact ⟨hev,by rw [if_neg (fun h=>hns (y h)),if_neg hns,hm];simp [h7,he]⟩)
   | (rcases mem_filter.mp (hR10_sub he) with ⟨F,h7⟩;obtain ⟨hev,hns,hm⟩:=hmem_E'.mp F
      exact ⟨hev,by rw [if_neg (fun h=>hns (y h)),if_neg hns,hm];simp [h7,he]⟩)
   | (rcases mem_filter.mp he with ⟨H,h7⟩;obtain ⟨hev,hns,hm⟩:=hmem_E'.mp H
      exact ⟨hev,by rw [if_neg (fun h=>hns (y h)),if_neg hns,hm];simp [h7]⟩))
 have hPcard:∀ i,(P i).card=(Qtgt i).card:=fun i=>by
   fin_cases i <;> [exact hP0 ▸ h01_7c;exact hP1 ▸ h01_n7c;exact hP2 ▸ hEbd_card.symm;exact hP3 ▸ hVin_card;
     exact hP4 ▸ h00_7c;exact hP5 ▸ hVmid00_c;exact hP6 ▸ hR00_card.symm;exact hP7 ▸ h10_7c;
     exact hP8 ▸ hVmid10_c;exact hP9 ▸ hR10_card.symm;exact hP10 ▸ h11_7c;exact hP11 ▸ h11_n7c]
 have hQeq:∀ i,Qtgt i=Q i:=fun i=>Finset.eq_of_subset_of_card_le (hQtgt_sub i) (by
   by_contra! hlt;have hsum_lt:=Finset.sum_lt_sum (fun j _=>card_le_card (hQtgt_sub j)) ⟨i,mem_univ i,hlt⟩
   have hsumQ:∑ j:Fin 12,(Q j).card=(evenLabels N).card:=by rw [← Finset.card_biUnion (fun a _ b _ hab=>hQd a b hab),← hQU]
   have hsumP:∑ j:Fin 12,(P j).card=(evenLabels N).card:=by rw [← Finset.card_biUnion (fun a _ b _ hab=>hPd a b hab),← hPU,L,card_evenLabels]
   have hPQ:∑ j:Fin 12,(P j).card=∑ j:Fin 12,(Qtgt j).card:=sum_congr rfl fun j _=>hPcard j
   omega)
 obtain ⟨⟨σ,hσ⟩⟩:=equivOfDisj P Q hPU hQU hPd hQd fun i=>(hPcard i).trans (hQeq i ▸ rfl)
 have hσ':∀ i v,v ∈ P i->∀ E:v ∈ V_set m n,(σ ⟨v,E⟩).val ∈ Qtgt i:=fun i v hp E =>
   hQeq i ▸ hσ i v hp E
 have hf:∀ i {a b v} (hp:P i=V_slice m n a b) (E:v ∈ V_set m n) (H:a<=colIdx v) (F:colIdx v < b),
     (σ ⟨v,E⟩).val ∈ Qtgt i:=fun i _ _ _ hp E H F=>hσ' i _ (hp ▸ mem_filter.mpr ⟨E,H,F⟩) E
 refine ⟨⟨u,B,I,c₁,c₂,c₃,c₄,h8,h9,h5,v1,
   hc₁_safe,h01_lo,h01_hi,h00_lo,h00_hi,h10_lo,h10_hi,h11_lo,h11_hi,σ,hVs_c,?_,?_,?_,?_,?_,?_,?_⟩⟩
 . intro v E H F;by_cases hbd:v ∈ v3
   . exact y (hσ' 2 v (hP2 ▸ hbd) E)
   . have hvin:v ∈ V_in:=(v2 ▸ (mem_filter.mpr ⟨E,H,F⟩:v ∈ V_slice m n c₁ c₂) |> mem_union.mp).resolve_left hbd;exact (mem_sdiff.mp (hσ' 3 v (hP3 ▸ hvin) E)).1
 . intro v E hbd;exact hEbd_hi (hσ' 2 v (hP2 ▸ mem_union.mpr (hbd.imp (fun h=>mem_filter.mpr ⟨E,h⟩) (fun h=>mem_filter.mpr ⟨E,h⟩))) E)
 . intro D;rcases D with ⟨⟨⟩,⟨⟩⟩ <;> [exact hV00_c;exact hV01_c;exact hV10_c;exact hV11_c]
 . intro D v E H F;rcases D with ⟨⟨⟩,⟨⟩⟩ <;>
     [exact hf 4 hP4 E H F;exact hf 0 hP0 E H F;exact hf 7 hP7 E H F;exact hf 10 hP10 E H F]
 . intro D v E H F;rcases D with ⟨⟨⟩,⟨⟩⟩
   . by_cases h3:colIdx v < c₃ - m
     . exact (mem_sdiff.mp (hf 5 hP5 E H h3)).1
     . exact hR00_sub (hf 6 hP6 E (by omega) F)
   . exact hf 1 hP1 E H F
   . by_cases h4:colIdx v < c₄ - m
     . exact (mem_sdiff.mp (hf 8 hP8 E H h4)).1
     . exact hR10_sub (hf 9 hP9 E (by omega) F)
   . exact hf 11 hP11 E H F
 . exact ⟨R00,hR00_sub,hR00_card,hR00_ord,fun v E H F=>hf 6 hP6 E H F⟩
 . exact ⟨R10,hR10_sub,hR10_card,hR10_ord,fun v E H F=>hf 9 hP9 E H F⟩⟩
lemma k9 {m n W:ℕ} (hm:3<=m) (hmn:m<=n)
   (hN:25000<=m*n) (hWN:10*W<=m*n) (hm2W:m+2<=W)
   (hEw:W<=(E_wild4 (m*n)).card) (hEhi:m+3<=(E_wild4_hi (m*n)).card) : Nonempty (y5 m n W) := @k9_box.down m n W hm hmn hN hWN hm2W hEw hEhi
inductive ka where
 | n:ka
 | x:ℕ->ka
 | y:ℕ->ℕ->ka
 | c:ℕ->ka
 deriving DecidableEq
inductive kb where
 | s:ka->ka->kb
 | a:ka->kb
 deriving DecidableEq
def kd (c w_num:ℕ) (A:y4):ℕ :=
 let e:=(w_num*S3)/10000
 let d:=(if A=(false,false) then cdiv (15*e) 8 else 0)+cdiv (30*S3) c
 cdiv (S3*S3) (S3 - d)
def ke (c w_num:ℕ) (D:y4):ℕ :=
 let e:=(w_num*S3)/10000
 let d:=(if D=(false,false) then cdiv (15*e) 8 else 0)+cdiv (30*S3) c
 cdiv (S3*S3) (S3 - d)
def kf (c e w_num:ℕ) (D:y4):ℕ :=
 let i:=(w_num*S3)/10000
 let d :=
   if D=(false,true)\/D=(true,true) then cdiv (60*S3) (c4 D*c)
   else cdiv (cdiv (15*S3) e+cdiv (90*S3) c) (c4 D)
 let h:=(if D=(false,false) then cdiv (15*i) 8 else 0)+cdiv (30*S3) c+d
 cdiv (S3*S3) (S3 - h)
def kg (c d:ℕ):ℕ :=
 cdiv d 7+cdiv (30*d) c
def kh (e d:ℕ) (c:Bool) (M:y4) (h:ℕ):List ℕ :=
 ksList.map (ewMaskNat dpTblLit e d c M h)
structure kj where
 rO:ℕ
 rU:ℕ
 f7A:ℕ
 eX:ℕ
 eY:ℕ
 eY7:ℕ
 u0:ℕ
 u1:ℕ
 ewXPlain:List ℕ
 ewXLeft:List ℕ
 ewY:List ℕ
 baseCov:List (ℕ × ℕ)
def kk (c d w_num i U:ℕ) (y:List (ℕ × ℕ)) (A D:y4):kj :=
 let J:=kd c w_num A
 let G:=kf c d w_num D
 let q:=cdiv (30*J) c
 let w:=cdiv (30*G) c
 let F:=4*(cdiv ((i - 1)*J) 1009+(U+i - 1)*q)
 let Y:=F+(if D=(false,true)\/D=(false,false) then 2*(cdiv (32*J) c+q) else 0)
 let E:=4*(cdiv ((i - 1)*G) 1009+(U+i - 1)*w)
 let T:=E+(if D=(false,true)\/D=(false,false) then 4*cdiv (30*G) (c4 D*c) else 0)
 let e:=kh c d true D G
 let L:=kh c d false A J
 let k:=D=(true,false)\/D=(true,true)
 let u:y4:=if D=(true,false) then (false,false) else (true,false)
 let j:=ke c w_num u
 let B:=kg c j
 let v:=kh c d true u j
 let h:=cdiv (cdiv (cdiv (15*S3) d+cdiv (60*S3) c) (c4 D)*G) S3
 let Q:=if k then T+h else T
 let K:=cdiv (h*S3) (S3 - B)
 let x:=if k then zipWith (fun Z W=>Z+cdiv (K*W) S3) e v else e
 let P:=kg c J
 let S:=kg c G
 let H:=cdiv (cdiv (cdiv (15*S3) d+cdiv (90*S3) c) (c4 D)*G) S3
 let I:=cdiv (cdiv (cdiv (15*S3) d+cdiv (150*S3) c) (c4 D)*G) S3
 let u0:=S3 - S - H
 let u1:=(S3/7) - I - cdiv (30*G) c
 ⟨J,G,P,Y,T,Q,u0,u1,e,x,L,y⟩
def kl (d v u q w:ℕ) (j i:List ℕ) (e:List (ℕ × ℕ)) (h:ℕ):ka->ℕ
 | .n=>0
 | .x ki =>
     match ksList[ki]?,j[ki]? with
     | some k,some ewX_k =>
         if d > q then
           let tauX:=((d - q)*S3)/v
           if tauX > 0 then h - cdiv ((4 ^ k)*ewX_k*(S3 ^ k)) (1000*(tauX ^ k)) else 0
         else 0
     | _,_=>0
 | .y ki rt =>
     match ksList[ki]?,i[ki]? with
     | some k,some ewY_k =>
         if 0 < d/\ewY_k*(S3 ^ k)<=1000*d*(rt ^ k) then
           h - (w+cdiv (4*u*rt) S3)
         else 0
     | _,_=>0
 | .c idx =>
     match e[idx]? with
     | none=>0
     | some (tc,d_cov) =>
         if cdiv (v*d_cov) S3 < d then h - (w+cdiv (4*u*tc) S3) else 0
def km (p:kj) (d c:ℕ):kb->ℕ
 | .s c0 c1 =>
     let h0:=kl c p.rO p.rU p.eX p.eY p.ewXPlain p.ewY p.baseCov p.u0 c0
     let h:=if p.f7A < c then
       kl (c - p.f7A) p.rO p.rU p.eX p.eY7 p.ewXLeft p.ewY p.baseCov p.u1 c1
       else 0
     min S3 (h0+h+d)
 | .a ca =>
     let e:=if p.f7A < c then
       kl (c - p.f7A) p.rO p.rU p.eX p.eY7 p.ewXLeft p.ewY p.baseCov S3 ca
       else 0
     min S3 (e+d)
def kn (p:kj) (c:ℕ) (d:List kb):Bool :=
 decide (0 < c) && decide (S3<=d.foldl (km p c) c)
lemma ko:(0:R) < S3:=by norm_num [S3]
lemma kp:mScale=1000*S3:=by norm_num [mScale,S3]
lemma kq?_mem {d k:ℕ} (h:ksList[d]?=some k):k ∈ ksList/\2<=k:=by
 have c:=List.mem_of_getElem? h;have e:2<=k:=by
   simp only [ksList,List.mem_cons,List.not_mem_nil,or_false] at c;rcases c with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> norm_num
 exact ⟨c,e⟩
lemma kr {k:R} (_hMc:0 < k) {S:R} (B:0<=S) (c:ℕ)
   (u:(c:R) < S3) (w:k*(1 - (c:R)/S3)<=S) :
   k<=((cdiv (S3*S3) (S3 - c):ℕ):R)/S3*S:=by
 have h:(0:R) < S3:=ko;have d:c < S3:=by exact_mod_cast u
 have q:0 < S3 - c:=Nat.sub_pos_of_lt d;have i:c<=S3:=d.le;have y:(S3:R)/(S3 - c:ℕ)=((S3*S3:ℕ):R)/(S3 - c:ℕ)/S3:=by
   rw [cast_mul];field_simp [h.ne']
 have x:((S3*S3:ℕ):R)/(S3 - c:ℕ)<=(cdiv (S3*S3) (S3 - c):R):=cdiv_ge q;have j:(S3:R)/((S3 - c:ℕ):R)<=(cdiv (S3*S3) (S3 - c):R)/S3:=by
   rw [y];exact y0 x h.le
 have v:((S3 - c:ℕ):R)/S3=1 - (c:R)/S3:=by
   rw [cast_sub i,sub_div,div_self h.ne']
 have e:0 < 1 - (c:R)/S3:=sub_pos.mpr ((div_lt_one h).mpr u);have A:k<=S/(1 - (c:R)/S3):=(le_div_iff₀ e).mpr w;have D:S/(1 - (c:R)/S3)=((S3:R)/((S3 - c:ℕ):R))*S:=by
   rw [← v];field_simp [h.ne']
 rw [D] at A;exact A.trans (y2 j B)
lemma kt {N:ℕ} (isOdd:Bool) (M:y4) :
   ((c4 M:R)/30*(N:R) - (c4 M:R)<=((parityClass4 N isOdd M).card:R)) /\
     (((parityClass4 N isOdd M).card:R)<=(c4 M:R)/30*(N:R)+(c4 M:R)):=by
 have e:=abs_le.mp (crt_div_class_card4 N 1 (by norm_num) (by norm_num) isOdd M);have c:(parityClass4 N isOdd M).filter (fun x=>1 ∣ x)=parityClass4 N isOdd M:=by ext x;simp
 have d:((c4 M:R)/30*(N:R))/((1:ℕ):R)=(c4 M:R)/30*(N:R):=(by norm_num);rw [c,d] at e;exact ⟨by linarith,by linarith⟩
lemma ku {w_num N:ℕ} :
   (((w_num*(N/2))/10000:ℕ):R)<=(((w_num*S3)/10000:ℕ):R)/S3*((N:R)/2):=by
 have d:(w_num*S3)/10000=w_num*100000:=(by norm_num [S3];omega);have c:((w_num*100000:ℕ):R)/S3=(w_num:R)/10000:=by
   rw [cast_mul];push_cast [S3];ring
 rw [d,c];have h1:(((w_num*(N/2))/10000:ℕ):R)<=(w_num:R)*((N/2:ℕ):R)/10000:=by
   rw [le_div_iff₀ (by norm_num)];exact_mod_cast div_mul_le_self (w_num*(N/2)) 10000
 have e:((N/2:ℕ):R)<=(N:R)/2:=by
   rw [le_div_iff₀ (by norm_num)];exact_mod_cast div_mul_le_self N 2
 have h3:(w_num:R)*((N/2:ℕ):R)/10000<=(w_num:R)*((N:R)/2)/10000 :=
   y0 (y3 e (cast_nonneg _)) (by norm_num)
 linarith
lemma kv {d w_num m n:ℕ} (y:25000<=m*n) (v:d<=m*n)
   (k:0 < d) (isOdd:Bool) {c:Finset ℕ}
   (e:c ⊆ if isOdd then O_wild4 (m*n) else E_wild4 (m*n))
   (i:c.card=(w_num*((m*n)/2))/10000) (M:y4)
   (h:((if M=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) d) < S3) :
   ((c4 M:R)/30*((m*n:ℕ):R))<=(kd d w_num M:R)/S3 *
     (((if M=(false,false) then parityClass4 (m*n) isOdd M \ c else parityClass4 (m*n) isOdd M).card:R)):=by
 set N:=m*n;have q:(0:R) < S3:=ko;have hc4pos:(0:R) < c4 M:=by exact_mod_cast c4_pos M
 have hcrt:=(kt isOdd M (N:=N)).1;have h30:=k0 M k v (by positivity) (r:=S3) (U_c:=(c4 M:R)/30*(N:R)) (by rw [div_self q.ne',one_mul]);apply kr (by positivity) (cast_nonneg _) _ (by exact_mod_cast h);by_cases hM:M=(false,false)
 . subst hM;have j:c ⊆ parityClass4 N isOdd (false,false):=by
     cases isOdd <;> simp only [↓reduceIte,Bool.false_eq_true] at e ⊢
     . exact e.trans (E_wild4_subset y)
     . exact e.trans (O_wild4_subset y)
   have w:((parityClass4 N isOdd (false,false) \ c).card:R)=((parityClass4 N isOdd (false,false)).card:R) - (c.card:R):=by
     rw [card_sdiff_of_subset j,cast_sub (card_le_card j)]
   have x:=ku (w_num:=w_num) (N:=N);rw [← i] at x;have u:(15:R)/8*(((w_num*S3)/10000:ℕ):R)<=(cdiv (15*((w_num*S3)/10000)) 8:R):=by
     have:=cdiv_ge (a:=15*((w_num*S3)/10000)) (by norm_num:0 < 8);rw [cast_mul] at this;push_cast at this;linarith
   have hWS:(c.card:R)<=((cdiv (15*((w_num*S3)/10000)) 8:ℕ):R)/S3*((c4 (false,false):R)/30*(N:R)):=by
     rw [show (c4 (false,false):R)=8 by norm_num [c4]];rw [show (((w_num*S3)/10000:ℕ):R)/S3*((N:R)/2)=(15/8*(((w_num*S3)/10000:ℕ):R))/S3*(8/30*(N:R)) by ring] at x;exact x.trans (y2 (y0 u q.le) (by positivity))
   simp only [↓reduceIte,w,cast_add];rw [show ((c4 (false,false):R)/30*(N:R))*(1 - ((cdiv (15*((w_num*S3)/10000)) 8:R)+(cdiv (30*S3) d:R))/S3) =
       (c4 (false,false):R)/30*(N:R) - ((cdiv (15*((w_num*S3)/10000)) 8:R)/S3*((c4 (false,false):R)/30*(N:R))) - ((cdiv (30*S3) d:R)/S3*((c4 (false,false):R)/30*(N:R))) by ring]
   linarith
 . simp only [if_neg hM,zero_add];rw [show ((c4 M:R)/30*(N:R))*(1 - ((cdiv (30*S3) d:ℕ):R)/S3) =
       (c4 M:R)/30*(N:R) - ((cdiv (30*S3) d:ℕ):R)/S3*((c4 M:R)/30*(N:R)) by ring];linarith
lemma kw {d w_num m n:ℕ} (q:25000<=m*n) (k:d<=m*n)
   (j:0 < d) {c:Finset ℕ} (i:c ⊆ O_wild4 (m*n))
   (h:c.card=(w_num*((m*n)/2))/10000) (A:y4)
   (e:((if A=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) d) < S3) :
   ((c4 A:R)/30*((m*n:ℕ):R))<=(kd d w_num A:R)/S3*((O'_class4 (m*n) c A).card:R) :=
 kv q k j true i h A e
lemma kx {d w_num m n:ℕ} (q:25000<=m*n) (k:d<=m*n)
   (j:0 < d) {c:Finset ℕ} (i:c ⊆ E_wild4 (m*n))
   (e:c.card=(w_num*((m*n)/2))/10000) (D:y4)
   (h:((if D=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) d) < S3) :
   ((c4 D:R)/30*((m*n:ℕ):R))<=(ke d w_num D:R)/S3*((E'_class4 (m*n) c D).card:R) :=
 kv q k j false i e D h
lemma ky {m n d c:ℕ} (k:m<=n) (e:d<=m*n)
   (i:c=Nat.sqrt d):(m:R)*(c:R)<=((m*n:ℕ):R):=by
 have j:m*m<=m*n:=Nat.mul_le_mul_left m k;have h:c*c<=m*n:=(i ▸ Nat.sqrt_le d).trans e;have hmul:(m*c)*(m*c)<=(m*n)*(m*n):=by
   calc (m*c)*(m*c)=(m*m)*(c*c):=by ring
     _<=(m*n)*(m*n):=Nat.mul_le_mul j h
 have q:m*c<=m*n:=(by nlinarith);exact_mod_cast q
private noncomputable def kz_box : PLift (
  ∀ {d e w_num m n W:ℕ} (_hm:3<=m) (_hmn:m<=n)
   (_hN:25000<=m*n) (_F:d<=m*n) (_i:0 < d) (_hsq:e=Nat.sqrt d)
   (h:y5 m n W) (_G:W=(w_num*((m*n)/2))/10000) (D:y4)
   (_I:((if D=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) d +
     (if D=(false,true)\/D=(true,true) then cdiv (60*S3) (c4 D*d)
      else cdiv (cdiv (15*S3) e+cdiv (90*S3) d) (c4 D))) < S3),
  ((c4 D:R)/30*((m*n:ℕ):R)) <=
     (kf d e w_num D:R)/S3*((U_strip4 m n h.c₁ h.c₂ h.c₃ h.c₄ D).card:R)) :=
  ⟨fun {d e w_num m n W} hm hmn hN F i hsq h G D I => by
 set N:=m*n;have B:(0:R) < S3:=ko;have y:0 < m:=by omega
 have L:0 < e:=by
   have:1<=d:=i
   have:=sqrt_pos.mpr this;omega
 have k:0 < c4 D:=c4_pos D;have hcrt:=(kt false D (N:=N)).1;have h30:(c4 D:R)<=((cdiv (30*S3) d:ℕ):R)/S3*((c4 D:R)/30*(N:R)):=by
   have T:(30:R)/(N:R)<=(30:R)/(d:R) :=
     y1 (by norm_num) (by exact_mod_cast i) (by exact_mod_cast F)
   have Z:(30:R)/(d:R)<=((cdiv (30*S3) d:ℕ):R)/S3:=by
     rw [le_div_iff₀ B]
     calc
       (30:R)/(d:R)*S3=((30*S3:ℕ):R)/(d:R):=by rw [cast_mul];push_cast;ring
       _<=_:=cdiv_ge i
   have heq:(c4 D:R)=((30:R)/(N:R))*((c4 D:R)/30*(N:R)):=by
     have Q:(N:R)≠0:=by exact_mod_cast (by omega:N≠0)
     field_simp [Q]
   have hmul:(30:R)/(N:R)*((c4 D:R)/30*(N:R)) <=
       ((cdiv (30*S3) d:ℕ):R)/S3*((c4 D:R)/30*(N:R)) :=
     y2 (T.trans Z) (by positivity)
   linarith
 have x:h.c₁<=h.c₂/\h.c₂+2*m<=h.c₃/\h.c₃+2*m<=h.c₄/\h.c₄<=N:=by
   have:=h.hc₁_safe;have:=h.h00_lo;have:=h.h00_hi;have:=h.h10_lo;have:=h.h10_hi
   have:=h.h11_lo;have:=h.h11_hi;omega
 have q:(E'_class4 N h.E_safe D).card <=
     (U_strip4 m n h.c₁ h.c₂ h.c₃ h.c₄ D).card +
       (if D=(false,true)\/D=(true,true) then 2 else m/2+3):=by
   have J:=h.hV_strip_card D;rcases D with ⟨⟨⟩,⟨⟩⟩
   . simp only [U_strip4,stripVStart,stripVEnd] at J ⊢;obtain ⟨w,u,h2⟩:=k6 y (by omega:h.c₂<=h.c₃ - m) (by omega:m<=h.c₃) (by omega:h.c₃<=N);have K:=abs_le.mp (card_U_slice_sub_V_slice y (by omega:h.c₂<=h.c₃) (by omega:h.c₃<=N));rw [w,card_union_of_disjoint u] at K;rw [if_neg (by decide)];dsimp only [N];omega
   . simp only [U_strip4,stripVStart,stripVEnd] at J ⊢;have K:=abs_le.mp (card_U_slice_sub_V_slice y (zero_le h.c₁) (by omega:h.c₁<=N));simp only [true_or,↓reduceIte];dsimp only [N];omega
   . simp only [U_strip4,stripVStart,stripVEnd] at J ⊢;obtain ⟨w,u,h2⟩:=k6 y (by omega:h.c₃<=h.c₄ - m) (by omega:m<=h.c₄) (by omega:h.c₄<=N);have K:=abs_le.mp (card_U_slice_sub_V_slice y (by omega:h.c₃<=h.c₄) (by omega:h.c₄<=N));rw [w,card_union_of_disjoint u] at K;rw [if_neg (by decide)];dsimp only [N];omega
   . simp only [U_strip4,stripVStart,stripVEnd] at J ⊢;have K:=abs_le.mp (card_U_slice_sub_V_slice y x.2.2.2 le_rfl);simp only [or_true,↓reduceIte];dsimp only [N] at K ⊢;omega
 let U:=((U_strip4 m n h.c₁ h.c₂ h.c₃ h.c₄ D).card:R);let A:=if D=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0;let j:=if D=(false,true)\/D=(true,true) then cdiv (60*S3) (c4 D*d)
   else cdiv (cdiv (15*S3) e+cdiv (90*S3) d) (c4 D)
 have hU_r:((E'_class4 N h.E_safe D).card:R) -
     (if D=(false,true)\/D=(true,true) then (2:R) else (m/2+3:ℕ))<=U:=by
   have:((E'_class4 N h.E_safe D).card:R)<=U +
       (if D=(false,true)\/D=(true,true) then (2:R) else (m/2+3:ℕ)):=by
     dsimp only [U];split_ifs at q ⊢ <;> exact_mod_cast q
   linarith
 have h_outer:(if D=(false,true)\/D=(true,true) then (2:R) else ((m/2+3:ℕ):R)) <=
     (j:R)/S3*((c4 D:R)/30*(N:R)):=by
   have H:(d:R)<=(N:R):=(by exact_mod_cast F);by_cases hD:D=(false,true)\/D=(true,true)
   . dsimp only [j];rw [if_pos hD,if_pos hD];have E:(c4 D:R)≠0:=by exact_mod_cast k.ne'
     have v:(d:R)≠0:=(by exact_mod_cast i.ne');have K:(2:R)<=(60*S3:R)/((c4 D*d:ℕ):R)/S3*((c4 D:R)/30*(N:R)):=by
       rw [cast_mul,show (60*(S3:R))/((c4 D:R)*(d:R))/S3*((c4 D:R)/30*(N:R)) =
           2*((N:R)/(d:R)) by field_simp [E,v,B.ne'];norm_num]
       linarith [(one_le_div (by exact_mod_cast i)).mpr H]
     have hcd:=cdiv_ge (a:=60*S3) (Nat.mul_pos k i);exact K.trans (y2 (y0 (by exact_mod_cast hcd) B.le) (by positivity))
   . dsimp only [j];rw [if_neg hD,if_neg hD];have hms:=ky hmn F hsq;have hm2:((m/2:ℕ):R)<=(N:R)/(2*(e:R)):=by
       have:((m/2:ℕ):R)<=(m:R)/2:=by rw [le_div_iff₀ (by norm_num)];exact_mod_cast div_mul_le_self m 2
       have:(m:R)/2<=(N:R)/(2*(e:R)):=by rw [div_le_div_iff₀ (by norm_num) (by positivity)];linarith
       linarith
     have S:((15:R)*S3/(e:R)+90*S3/(d:R))/(c4 D:R) <=
         (cdiv (cdiv (15*S3) e+cdiv (90*S3) d) (c4 D):R):=by
       refine (y0 ?_ (by positivity)).trans (cdiv_ge k);rw [cast_add];exact add_le_add (by simpa [cast_mul] using cdiv_ge (a:=15*S3) L)
         (by simpa [cast_mul] using cdiv_ge (a:=90*S3) i)
     have h3:(3:R)<=3*((N:R)/(d:R)):=(by linarith [(one_le_div (by exact_mod_cast i)).mpr H]);have h4:((m/2+3:ℕ):R)<=(((15:R)*S3/(e:R)+90*S3/(d:R))/(c4 D:R))/S3*((c4 D:R)/30*(N:R)):=by
       have E:(c4 D:R)≠0:=(by exact_mod_cast k.ne');have v:(d:R)≠0:=by exact_mod_cast i.ne'
       have h5:(e:R)≠0:=(by exact_mod_cast L.ne');rw [show (((15:R)*S3/(e:R)+90*S3/(d:R))/(c4 D:R))/S3*((c4 D:R)/30*(N:R)) =
           (N:R)/(2*(e:R))+3*((N:R)/(d:R)) by field_simp [E,v,h5,B.ne'];ring,cast_add]
       push_cast;linarith
     exact h4.trans (y2 (y0 S B.le) (by positivity))
 have hWE_term:(if D=(false,false) then (h.E_safe.card:R) else 0) <=
     (A:R)/S3*((c4 D:R)/30*(N:R)):=by
   by_cases hD:D=(false,false)
   . dsimp only [A];rw [if_pos hD,if_pos hD,hD];have hw:=ku (w_num:=w_num) (N:=N);rw [← G,← h.hE_card] at hw;have Y:(15:R)/8*(((w_num*S3)/10000:ℕ):R)<=(cdiv (15*((w_num*S3)/10000)) 8:R):=by
       have:=cdiv_ge (a:=15*((w_num*S3)/10000)) (by norm_num:0 < 8);rw [cast_mul] at this;push_cast at this;linarith
     rw [show (c4 (false,false):R)=8 from rfl];rw [show (((w_num*S3)/10000:ℕ):R)/S3*((N:R)/2)=(15/8*(((w_num*S3)/10000:ℕ):R))/S3*(8/30*(N:R)) by ring] at hw;exact hw.trans (y2 (y0 Y B.le) (by positivity))
   . dsimp only [A];rw [if_neg hD,if_neg hD];simp
 have hE'_lb:((c4 D:R)/30*(N:R)) - (c4 D:R) -
     (if D=(false,false) then (h.E_safe.card:R) else 0)<=((E'_class4 N h.E_safe D).card:R):=by
   by_cases hD:D=(false,false)
   . rw [hD,if_pos rfl];have P:h.E_safe ⊆ parityClass4 N false (false,false):=h.hE_sub.trans (E_wild4_subset hN);have hEc:((E'_class4 N h.E_safe (false,false)).card:R)=((parityClass4 N false (false,false)).card:R) - (h.E_safe.card:R):=by
       dsimp [E'_class4];rw [card_sdiff_of_subset P,cast_sub (card_le_card P)]
     have:=(kt false (false,false) (N:=N)).1;linarith
   . rw [if_neg hD,show E'_class4 N h.E_safe D=parityClass4 N false D by dsimp [E'_class4];rw [if_neg hD]];linarith
 change ((c4 D:R)/30*(N:R))<=(kf d e w_num D:R)/S3*U;apply kr (by positivity) (cast_nonneg _) _ (by exact_mod_cast I);change (c4 D:R)/30*(N:R)*(1 - ((A+cdiv (30*S3) d+j:ℕ):R)/S3)<=U;rw [cast_add,cast_add,show (c4 D:R)/30*(N:R)*(1 - ((A:R)+(cdiv (30*S3) d:R)+(j:R))/S3) =
     (c4 D:R)/30*(N:R) - (A:R)/S3*((c4 D:R)/30*(N:R)) -
     (cdiv (30*S3) d:R)/S3*((c4 D:R)/30*(N:R)) - (j:R)/S3*((c4 D:R)/30*(N:R)) by ring]
 linarith⟩
lemma kz {d e w_num m n W:ℕ} (hm:3<=m) (hmn:m<=n)
   (hN:25000<=m*n) (F:d<=m*n) (i:0 < d) (hsq:e=Nat.sqrt d)
   (h:y5 m n W) (G:W=(w_num*((m*n)/2))/10000) (D:y4)
   (I:((if D=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) d +
     (if D=(false,true)\/D=(true,true) then cdiv (60*S3) (c4 D*d)
      else cdiv (cdiv (15*S3) e+cdiv (90*S3) d) (c4 D))) < S3) : ((c4 D:R)/30*((m*n:ℕ):R)) <=
     (kf d e w_num D:R)/S3*((U_strip4 m n h.c₁ h.c₂ h.c₃ h.c₄ D).card:R) := @kz_box.down d e w_num m n W hm hmn hN F i hsq h G D I
lemma Z00 {d N e:ℕ} {isOdd:Bool} {M:y4} {S:Finset ℕ}
   (i:d<=N) (h:0 < d) (v:S ⊆ parityClass4 N isOdd M)
   {c:R} (j:0<=c)
   (u:(c4 M:R)/30*(N:R)<=(e:R)/S3*c) :
   ((S.filter (fun x=>7 ∣ x)).card:R)<=(kg d e:R)/S3*c:=by
 have q:(0:R) < S3:=ko;have h7:=(abs_le.mp (crt_div_class_card4 N 7 (by norm_num) (by decide) isOdd M)).2;have hle:((S.filter (fun x=>7 ∣ x)).card:R) <=
     (((parityClass4 N isOdd M).filter (fun x=>7 ∣ x)).card:R) :=
   by exact_mod_cast card_le_card (filter_subset_filter _ v)
 have h1:(c4 M:R)/30*(N:R)/((7:ℕ):R)<=((cdiv e 7:ℕ):R)/S3*c:=by
   have k:=cdiv_ge (a:=e) (by norm_num:0 < 7)
   calc (c4 M:R)/30*(N:R)/((7:ℕ):R)<=((e:R)/S3*c)/7:=by norm_num at *;linarith
     _=((e:R)/7)/S3*c:=by ring
     _<=_:=y2 (y0 k q.le) j
 have h2:(c4 M:R)<=((cdiv (30*e) d:ℕ):R)/S3*c :=
   k0 M h i j u
 dsimp [kg];rw [cast_add,add_div,add_mul];linarith
lemma Z01 {m n W:ℕ} (e:y5 m n W) (D:y4) :
   let a:=stripVStart e.c₁ e.c₂ e.c₃ e.c₄ D
   let d:=stripCut7 e.d01 e.d00 e.d10 e.d11 D
   let bV:=stripVEnd (m*n) e.c₁ e.c₂ e.c₃ e.c₄ D
   let bU:=stripUEnd (m*n) e.c₁ e.c₂ e.c₃ e.c₄ m D
   a+m<=d/\d+m<=bU/\bU<=bV/\bV<=m*n:=by
 have h1:=e.hc₁_safe;have h2:=e.h01_lo;have h3:=e.h01_hi;have h4:=e.h00_lo;have h5:=e.h00_hi;have h6:=e.h10_lo;have h7:=e.h10_hi;have h8:=e.h11_lo;have h9:=e.h11_hi;rcases D with ⟨⟨⟩,⟨⟩⟩ <;> dsimp [stripVStart,stripCut7,stripVEnd,stripUEnd] <;> omega
lemma Z02 {α:Type*} [DecidableEq α] (s:Finset α) (p:α->Prop) [DecidablePred p] :
   (s.filter p).card+(s.filter (fun x=>¬ p x)).card=s.card:=by
 rw [← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h c=>c h)]
 congr 1;ext x;by_cases h:p x <;> simp [h]
lemma Z03 {m n W:ℕ} (h:y5 m n W) (D:y4) :
   (V_slice m n (stripVStart h.c₁ h.c₂ h.c₃ h.c₄ D) (stripCut7 h.d01 h.d00 h.d10 h.d11 D)).card =
     ((E'_class4 (m*n) h.E_safe D).filter (fun e=>7 ∣ e)).card:=by
 set a:=stripVStart h.c₁ h.c₂ h.c₃ h.c₄ D;set d:=stripCut7 h.d01 h.d00 h.d10 h.d11 D;set E:=stripVEnd (m*n) h.c₁ h.c₂ h.c₃ h.c₄ D;have hb:=Z01 h D;obtain ⟨y,x⟩:=k5 m n a d E (by omega) (by omega)
 classical
 let j:Fin m × Fin n->ℕ:=fun v=>if i:v ∈ V_set m n then (h.σ ⟨v,i⟩).val else 0
 have u:Set.InjOn j (V_set m n):=fun v₁ B v₂ A w=>by
   have hv1':v₁ ∈ V_set m n:=B;have hv2':v₂ ∈ V_set m n:=A;change (if i:v₁ ∈ V_set m n then (h.σ ⟨v₁,i⟩).val else 0) =
     (if i:v₂ ∈ V_set m n then (h.σ ⟨v₂,i⟩).val else 0) at w
   rw [dif_pos hv1',dif_pos hv2'] at w;have K:h.σ ⟨v₁,B⟩=h.σ ⟨v₂,A⟩:=Subtype.ext w;exact congrArg Subtype.val (h.σ.injective K)
 have hV7_le:(V_slice m n a d).card<=((E'_class4 (m*n) h.E_safe D).filter (fun e=>7 ∣ e)).card:=by
   have H:V_slice m n a d ⊆ V_set m n:=fun _ i=>(mem_filter.mp i).1
   rw [← card_image_of_injOn (u.mono H)];refine card_le_card fun e J=>?_
   rcases mem_image.mp J with ⟨v,i,rfl⟩;rcases mem_filter.mp i with ⟨k,F,G⟩;dsimp [j];rw [dif_pos k];exact h.hV_7 D v k F G
 have hVn7_le:(V_slice m n d E).card<=((E'_class4 (m*n) h.E_safe D).filter (fun e=>¬ 7 ∣ e)).card:=by
   have I:V_slice m n d E ⊆ V_set m n:=fun _ i=>(mem_filter.mp i).1
   rw [← card_image_of_injOn (u.mono I)];refine card_le_card fun e J=>?_
   rcases mem_image.mp J with ⟨v,i,rfl⟩;rcases mem_filter.mp i with ⟨k,F,G⟩;dsimp [j];rw [dif_pos k];exact h.hV_not7 D v k F G
 have hE_sp:((E'_class4 (m*n) h.E_safe D).filter (fun e=>7 ∣ e)).card +
     ((E'_class4 (m*n) h.E_safe D).filter (fun e=>¬ 7 ∣ e)).card=(E'_class4 (m*n) h.E_safe D).card :=
   Z02 (E'_class4 (m*n) h.E_safe D) (fun e=>7 ∣ e)
 have q:=h.hV_strip_card D;rw [y,card_union_of_disjoint x] at q;omega
lemma Z04 {e d m n W y:ℕ} (J:m<=n) (u:e<=m*n) (i:0 < e)
   (K:d=Nat.sqrt e) (k:y5 m n W) (D:y4) (h:ℕ)
   (hrU:(c4 D:R)/30*((m*n:ℕ):R)<=(y:R)/S3*((U_strip4 m n k.c₁ k.c₂ k.c₃ k.c₄ D).card:R))
   {val:R} (hval:val<=(m:R)/2+((h:R)/30)) :
   val <=
     ((cdiv (cdiv (cdiv (15*S3) d+cdiv (h*S3) e) (c4 D)*y) S3:ℕ):R)/S3 *
       ((U_strip4 m n k.c₁ k.c₂ k.c₃ k.c₄ D).card:R):=by
 set N:=m*n;set U_c:=((U_strip4 m n k.c₁ k.c₂ k.c₃ k.c₄ D).card:R);have E:(0:R) < S3:=ko;have I:0<=U_c:=cast_nonneg _;have v:0 < d:=by have:=sqrt_pos.mpr i;omega
 have j:0 < c4 D:=c4_pos D;have w:(e:R)<=(N:R):=by exact_mod_cast u
 have hms:=ky J u K;have hm2:(m:R)/2<=(N:R)/(2*(d:R)):=by
   rw [div_le_div_iff₀ (by norm_num) (by positivity)];linarith
 have hcN:(h:R)/30<=(h:R)/30*((N:R)/(e:R)) :=
   le_mul_of_one_le_right (by positivity) ((one_le_div (by exact_mod_cast i)).mpr w)
 let A:=cdiv (cdiv (15*S3) d+cdiv (h*S3) e) (c4 D);have hq0_ge:((15:R)*S3/(d:R)+(h:R)*S3/(e:R))/(c4 D:R)<=(A:R):=by
   refine (y0 ?_ (by positivity)).trans (cdiv_ge j);rw [cast_add];refine add_le_add ?_ ?_
   . simpa [cast_mul] using cdiv_ge (a:=15*S3) v
   . simpa [cast_mul] using cdiv_ge (a:=h*S3) i
 have G:val<=(((15:R)*S3/(d:R)+(h:R)*S3/(e:R))/(c4 D:R))/S3*((c4 D:R)/30*(N:R)):=by
   have B:(c4 D:R)≠0:=(by exact_mod_cast j.ne');have x:(e:R)≠0:=by exact_mod_cast i.ne'
   have H:(d:R)≠0:=(by exact_mod_cast v.ne');rw [show (((15:R)*S3/(d:R)+(h:R)*S3/(e:R))/(c4 D:R))/S3*((c4 D:R)/30*(N:R)) =
     (N:R)/(2*(d:R))+(h:R)/30*((N:R)/(e:R)) by field_simp [B,x,H,E.ne'];ring]
   linarith
 have q:val<=((A*y:ℕ):R)/S3/S3*U_c:=calc val
   _<=_:=G
   _<=(A:R)/S3*((c4 D:R)/30*(N:R)):=by gcongr
   _<=(A:R)/S3*((y:R)/S3*U_c):=by gcongr
   _=((A*y:ℕ):R)/S3/S3*U_c:=by rw [cast_mul];ring
 have F:=cdiv_ge (a:=A*y) (by exact_mod_cast ko);exact q.trans (y2 (y0 F E.le) I)
lemma Z05 {d e m n W w:ℕ} (v:m<=n) (k:d<=m*n) (j:0 < d)
   (q:e=Nat.sqrt d) (i:y5 m n W) (D:y4)
   (u:(c4 D:R)/30*((m*n:ℕ):R)<=(w:R)/S3*((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R))
   (h:ℕ) (x:(h:R)<=(m:R)/2+2) :
   (h:R) <=
     ((cdiv (cdiv (cdiv (15*S3) e+cdiv (60*S3) d) (c4 D)*w) S3:ℕ):R)/S3 *
       ((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R) :=
 Z04 v k j q i D 60 u (by norm_num;exact x)
private noncomputable def Z06_box : PLift (
  ∀ {j k m n W E:ℕ} (_hm:3<=m) (_hmn:m<=n)
   (_hN:25000<=m*n) (_B:j<=m*n) (_v:0 < j) (_hsq:k=Nat.sqrt j)
   (i:y5 m n W) (D:y4)
   (_K:(c4 D:R)/30*((m*n:ℕ):R)<=(E:R)/S3*((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R)),
  let a:=stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D
   let d:=stripCut7 i.d01 i.d00 i.d10 i.d11 D
   let bU:=stripUEnd (m*n) i.c₁ i.c₂ i.c₃ i.c₄ m D
   let U7:=U_slice m n a d
   let Un7:=U_slice m n (d+m) bU
   let f7D:=kg j E
   let cut7_0:=cdiv (cdiv (cdiv (15*S3) k+cdiv (90*S3) j) (c4 D)*E) S3
   let cut7_1:=cdiv (cdiv (cdiv (15*S3) k+cdiv (150*S3) j) (c4 D)*E) S3
   let u0:=S3 - f7D - cut7_0
   let u1:=(S3/7) - cut7_1 - cdiv (30*E) j
   U7 ⊆ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D /\
     Un7 ⊆ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D /\
     Disjoint U7 Un7 /\
     ((u0:R)/S3*((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R)<=(Un7.card:R)) /\
     ((u1:R)/S3*((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R)<=(U7.card:R))) :=
  ⟨fun {j k m n W E} hm hmn hN B v hsq i D K => by
 set a:=stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D;set d:=stripCut7 i.d01 i.d00 i.d10 i.d11 D;set bV:=stripVEnd (m*n) i.c₁ i.c₂ i.c₃ i.c₄ D;set bU:=stripUEnd (m*n) i.c₁ i.c₂ i.c₃ i.c₄ m D;have hS3:(0:R) < S3:=ko;have J:0 < m:=by omega
 have hb:=Z01 i D;dsimp only at hb;have w:U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D=U_slice m n a bU:=by
   rcases D with ⟨⟨⟩,⟨⟩⟩ <;> rfl
 have hsub7:U_slice m n a d ⊆ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D:=by
   rw [w];intro u hu;rcases mem_filter.mp hu with ⟨G,F,S⟩;exact mem_filter.mpr ⟨G,F,by omega⟩
 have I:U_slice m n (d+m) bU ⊆ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D:=by
   rw [w];intro u hu;rcases mem_filter.mp hu with ⟨G,F,S⟩;exact mem_filter.mpr ⟨G,by omega,S⟩
 have Z:Disjoint (U_slice m n a d) (U_slice m n (d+m) bU) :=
   disjoint_left.mpr fun u F S=>by
     have:=(mem_filter.mp F).2;have:=(mem_filter.mp S).2;omega
 have hV7:=Z03 i D;set x:=((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R);set f7D:=kg j E;set cut7_0:=cdiv (cdiv (cdiv (15*S3) k+cdiv (90*S3) j) (c4 D)*E) S3;set cut7_1:=cdiv (cdiv (cdiv (15*S3) k+cdiv (150*S3) j) (c4 D)*E) S3;have y:((S3 - f7D - cut7_0:ℕ):R)/S3*x<=((U_slice m n (d+m) bU).card:R):=by
   by_cases hle:S3<=f7D+cut7_0
   . rw [show S3 - f7D - cut7_0=0 by omega,cast_zero,zero_div,zero_mul];exact cast_nonneg _
   . rw [cast_sub (by omega),cast_sub (by omega)];obtain ⟨H,hd12⟩:=k4 m n a d (d+m) (by omega) (by omega);obtain ⟨hU_sp',T⟩:=k4 m n a (d+m) bU (by omega) (by omega);rw [H] at T;have hU_tot:(U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card =
         (U_slice m n a d).card+(U_slice m n d (d+m)).card+(U_slice m n (d+m) bU).card:=by
       rw [w,hU_sp',H,card_union_of_disjoint T,card_union_of_disjoint hd12]
     have P:(U_slice m n a d).card<=(V_slice m n a d).card+2:=by
       have:=abs_le.mp (card_U_slice_sub_V_slice J (by omega:a<=d) (by omega:d<=m*n));omega
     have Q:(U_slice m n d (d+m)).card<=m/2+1:=by
       have h:=card_U_slice_le_half_add J (by omega:d<=d+m) (by omega:d+m<=m*n);rwa [Nat.add_sub_cancel_left] at h
     have q:E'_class4 (m*n) i.E_safe D ⊆ parityClass4 (m*n) false D:=by
       dsimp [E'_class4];split_ifs <;> [exact sdiff_subset;exact fun _ h=>h]
     have hf7:=Z00 B v q (cast_nonneg _) K;have hcut0:=Z04 hmn B v hsq i D 90 K (val:=(m/2+3:ℕ)) (by
       have hm2:((m/2:ℕ):R)<=(m:R)/2:=(by rw [le_div_iff₀ (by norm_num)];exact_mod_cast div_mul_le_self m 2);rw [cast_add];push_cast;linarith)
     have hcard_r:((U_slice m n (d+m) bU).card:R)=x - ((U_slice m n a d).card:R) - ((U_slice m n d (d+m)).card:R):=by
       rw [show (U_slice m n (d+m) bU).card=(U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card -
         ((U_slice m n a d).card+(U_slice m n d (d+m)).card) by omega,cast_sub (by omega),cast_add];ring
     have F:((U_slice m n a d).card:R)<=((V_slice m n a d).card:R)+2:=(by exact_mod_cast P);have S:((U_slice m n d (d+m)).card:R)<=((m/2:ℕ):R)+1:=by exact_mod_cast Q
     have hV7r:((V_slice m n a d).card:R)=(((E'_class4 (m*n) i.E_safe D).filter (fun e=>7 ∣ e)).card:R):=by exact_mod_cast hV7
     have hcut0':((m/2:ℕ):R)+3<=(cut7_0:R)/S3*x:=(by simpa [cast_add] using hcut0);have hmul:((S3:R) - f7D - cut7_0)/S3*x=x - ((f7D:R)/S3*x+(cut7_0:R)/S3*x):=by field_simp [hS3.ne'];ring
     linarith
 have A:(((S3/7) - cut7_1 - cdiv (30*E) j:ℕ):R)/S3*x<=((U_slice m n a d).card:R):=by
   by_cases hle:S3/7<=cut7_1+cdiv (30*E) j
   . rw [show (S3/7) - cut7_1 - cdiv (30*E) j=0 by omega,cast_zero,zero_div,zero_mul];exact cast_nonneg _
   . rw [cast_sub (by omega),cast_sub (by omega)];have L:(V_slice m n a d).card<=(U_slice m n a d).card+2:=by
       have:=abs_le.mp (card_U_slice_sub_V_slice J (by omega:a<=d) (by omega:d<=m*n));omega
     have h6:(E'_class4 (m*n) i.E_safe D).filter (fun e=>7 ∣ e)=(parityClass4 (m*n) false D).filter (fun e=>7 ∣ e):=by
       ext e;simp only [mem_filter];constructor
       . rintro ⟨he,hd⟩;dsimp [E'_class4] at he;split_ifs at he <;> [exact ⟨(mem_sdiff.mp he).1,hd⟩;exact ⟨he,hd⟩]
       . rintro ⟨he,hd⟩;dsimp [E'_class4];split_ifs
         . exact ⟨mem_sdiff.mpr ⟨he,fun hs=>seven_not_dvd_of_E_wild4 hN (i.hE_sub hs) hd⟩,hd⟩
         . exact ⟨he,hd⟩
     have h7_lb:=(abs_le.mp (crt_div_class_card4 (m*n) 7 (by norm_num) (by decide) false D)).1;have hE_ub:x<=(c4 D:R)/30*((m*n:ℕ):R)+(c4 D:R)+2:=by
       have U:U_slice m n a bU ⊆ U_slice m n a bV:=fun u hu=>by
         rcases mem_filter.mp hu with ⟨G,F,S⟩;exact mem_filter.mpr ⟨G,F,by omega⟩
       have F:(U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card<=(U_slice m n a bV).card:=w ▸ card_le_card U;have S:=abs_le.mp (card_U_slice_sub_V_slice J (by omega:a<=bV) (by omega:bV<=m*n));have h3:=i.hV_strip_card D;have q:E'_class4 (m*n) i.E_safe D ⊆ parityClass4 (m*n) false D:=by
         dsimp [E'_class4];split_ifs <;> [exact sdiff_subset;exact fun _ h=>h]
       have h4:(E'_class4 (m*n) i.E_safe D).card<=(parityClass4 (m*n) false D).card:=card_le_card q;have h5:=(kt false D (N:=m*n)).2;have Y:(U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card<=(parityClass4 (m*n) false D).card+2:=by dsimp only [a,bV] at F S;omega
       have:x<=((parityClass4 (m*n) false D).card:R)+2:=by dsimp only [x];exact_mod_cast Y
       linarith
     have hc4_8:(c4 D:R)<=8:=(by exact_mod_cast c4_le_8 D);have hcut1:=Z04 hmn B v hsq i D 150 K (val:=5) (by
       have:(0:R)<=(m:R)/2:=by positivity
       push_cast;linarith)
     have h30:(c4 D:R)<=((cdiv (30*E) j:ℕ):R)/S3*x:=k0 D v B (cast_nonneg _) K;have h7:((S3/7:ℕ):R)/S3<=1/7:=by
       have F:((S3/7:ℕ):R)<=(S3:R)/7:=(by rw [le_div_iff₀ (by norm_num)];exact_mod_cast div_mul_le_self S3 7);exact (y0 F hS3.le).trans_eq (by field_simp [hS3.ne'])
     have hU7_r:((V_slice m n a d).card:R) - 2<=((U_slice m n a d).card:R):=by
       have:((V_slice m n a d).card:R)<=((U_slice m n a d).card:R)+2:=by exact_mod_cast L
       linarith
     have hV7r:((V_slice m n a d).card:R)=(((parityClass4 (m*n) false D).filter (fun e=>7 ∣ e)).card:R):=by
       rw [← h6];exact_mod_cast hV7
     have h7c:((7:ℕ):R)=7:=(by norm_num);rw [h7c] at h7_lb;have h1d:=y2 h7 (cast_nonneg (U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card);have hdec:((((S3/7:ℕ):R) - cut7_1 - cdiv (30*E) j)/S3)*x =
         ((S3/7:ℕ):R)/S3*x - ((cut7_1:R)/S3*x+(cdiv (30*E) j:R)/S3*x):=by ring
     linarith
 exact ⟨hsub7,I,Z,y,A⟩⟩
lemma Z06 {j k m n W E:ℕ} (hm:3<=m) (hmn:m<=n)
   (hN:25000<=m*n) (B:j<=m*n) (v:0 < j) (hsq:k=Nat.sqrt j)
   (i:y5 m n W) (D:y4)
   (K:(c4 D:R)/30*((m*n:ℕ):R)<=(E:R)/S3*((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R)) : let a:=stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D
   let d:=stripCut7 i.d01 i.d00 i.d10 i.d11 D
   let bU:=stripUEnd (m*n) i.c₁ i.c₂ i.c₃ i.c₄ m D
   let U7:=U_slice m n a d
   let Un7:=U_slice m n (d+m) bU
   let f7D:=kg j E
   let cut7_0:=cdiv (cdiv (cdiv (15*S3) k+cdiv (90*S3) j) (c4 D)*E) S3
   let cut7_1:=cdiv (cdiv (cdiv (15*S3) k+cdiv (150*S3) j) (c4 D)*E) S3
   let u0:=S3 - f7D - cut7_0
   let u1:=(S3/7) - cut7_1 - cdiv (30*E) j
   U7 ⊆ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D /\
     Un7 ⊆ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D /\
     Disjoint U7 Un7 /\
     ((u0:R)/S3*((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R)<=(Un7.card:R)) /\
     ((u1:R)/S3*((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R)<=(U7.card:R)) := @Z06_box.down j k m n W E hm hmn hN B v hsq i D K
def Z07 (m n c₁ c₂ c₃ c₄:ℕ) (D:y4):Finset (Fin m × Fin n) :=
 V_slice m n (stripVStart c₁ c₂ c₃ c₄ D) (stripVEnd (m*n) c₁ c₂ c₃ c₄ D)
def Z08 (m n c₃ c₄:ℕ) (D:y4):Finset (Fin m × Fin n) :=
 if D=(true,false) then V_slice m n (c₃ - m) c₃
 else if D=(true,true) then V_slice m n (c₄ - m) c₄
 else ∅
def Z09 (m n c₁ c₂:ℕ) (D:y4):Finset (Fin m × Fin n) :=
 if D=(false,true) then V_slice m n c₁ (c₁+m)
 else if D=(false,false) then V_slice m n (c₂ - m) c₂
 else ∅
lemma Z0a (x:ℕ):0<=W_Q x:=by
 dsimp [W_Q];exact sum_nonneg fun q _=>by split_ifs <;> positivity
open Classical in
lemma Z0b {q u N m n W Y ki k A:ℕ}
   (hsq:u=Nat.sqrt q) (L:0 < q) (P:q<=N) (hN:25000<=N)
   (J:N=m*n) (d:y5 m n W) (D:y4)
   (hrU:(c4 D:R)/30*(N:R)<=(Y:R)/S3*((U_strip4 m n d.c₁ d.c₂ d.c₃ d.c₄ D).card:R))
   (Q:ksList[ki]?=some k) (G:(kh q u true D Y)[ki]?=some A) :
   ∑ v ∈ Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D,
     (if hv:v ∈ V_set m n then W_Q (d.σ ⟨v,hv⟩).val else 0) ^ k <=
     (A:R)/mScale*((U_strip4 m n d.c₁ d.c₂ d.c₃ d.c₄ D).card:R):=by
 subst J;have E:=(kq?_mem Q).1;have F:A=ewMaskNat dpTblLit q u true D Y k:=by
   dsimp [kh] at G;rw [getElem?_map,Q] at G;cases G;rfl
 rw [F];let i:Fin m × Fin n->ℕ:=fun v=>if hv:v ∈ V_set m n then (d.σ ⟨v,hv⟩).val else 0
 have T:Set.InjOn i (Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D):=fun v₁ hv1 v₂ hv2 I=>by
   have h1:=(mem_filter.mp hv1).1;have h2:=(mem_filter.mp hv2).1;dsimp [i] at I;rw [dif_pos h1,dif_pos h2] at I;exact congrArg Subtype.val (d.σ.injective (Subtype.ext I))
 have x:(Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D).image i ⊆ parityClass4 (m*n) false D:=by
   intro e he;rcases mem_image.mp he with ⟨v,hv,rfl⟩;have j:=(mem_filter.mp hv).1;dsimp [i];rw [dif_pos j];have hev:=(d.σ ⟨v,j⟩).2;have hpc:(d.σ ⟨v,j⟩).val ∈ evenLabels (m*n):=hev;have K:=mem_evenLabels.mp hpc;have H:maskOf4 (d.σ ⟨v,j⟩).val=D:=by
     have hb:=Z01 d D;have U:=(mem_filter.mp hv).2;dsimp [Z07,V_slice] at hv;have S:(stripCut7 d.d01 d.d00 d.d10 d.d11 D<=colIdx v/\colIdx v < stripVEnd (m*n) d.c₁ d.c₂ d.c₃ d.c₄ D) \/
         (stripVStart d.c₁ d.c₂ d.c₃ d.c₄ D<=colIdx v/\colIdx v < stripCut7 d.d01 d.d00 d.d10 d.d11 D):=by
       by_cases hlt:colIdx v < stripCut7 d.d01 d.d00 d.d10 d.d11 D
       . exact Or.inr ⟨U.1,hlt⟩
       . exact Or.inl ⟨le_of_not_lt hlt,U.2⟩
     have w:(d.σ ⟨v,j⟩).val ∈ E'_class4 (m*n) d.E_safe D:=by
       rcases S with ⟨Z,hR⟩ | ⟨Z,hR⟩
       . exact (mem_filter.mp (d.hV_not7 D v j Z hR)).1
       . exact (mem_filter.mp (d.hV_7 D v j Z hR)).1
     dsimp [E'_class4] at w;split_ifs at w
     . exact ((mem_filter.mp (mem_sdiff.mp w).1).2 |> fun h =>
         by simp only [Bool.and_eq_true,beq_iff_eq] at h;exact h.2)
     . exact ((mem_filter.mp w).2 |> fun h =>
         by simp only [Bool.and_eq_true,beq_iff_eq] at h;exact h.2)
   refine mem_filter.mpr ⟨mem_Icc.mpr ⟨K.1,K.2.1⟩,?_⟩;simp [K.2.2,H]
 have B:∑ v ∈ Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D,
     (if hv:v ∈ V_set m n then W_Q (d.σ ⟨v,hv⟩).val else 0) ^ k =
     ∑ v ∈ Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D,(W_Q (i v)) ^ k :=
   sum_congr rfl fun v hv=>by
     have j:v ∈ V_set m n:=(mem_filter.mp hv).1;dsimp [i];rw [dif_pos j,dif_pos j]
 have y:∑ v ∈ Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D,(W_Q (i v)) ^ k =
     ∑ e ∈ (Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D).image i,(W_Q e) ^ k :=
   (Finset.sum_image (f:=fun e=>(W_Q e) ^ k) (g:=i) T).symm
 have h1:∑ e ∈ (Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D).image i,(W_Q e) ^ k <=
     (ewMaskNat dpTblLit q u true D Y k:R)/mScale *
       ((U_strip4 m n d.c₁ d.c₂ d.c₃ d.c₄ D).card:R) :=
   ewMaskNat_sound hsq L P hN (isOdd:=false) (M:=D) x E hrU
 rw [B,y];exact h1
open Classical in
lemma Z0c {M:y4} {N r:ℕ} {U_c:R} (hN:0 < N) (c:0<=U_c)
   (d:(c4 M:R)/30*(N:R)<=(r:R)/S3*U_c):0 < U_c:=by
 have:(0:R) < (c4 M:R)/30*N:=by have:=c4_pos M;positivity
 by_contra hle;push Not at hle;rw [le_antisymm hle c,mul_zero] at d;linarith
lemma Z0d {M:y4} {N r:ℕ} {U_c:R} (hN:0 < N)
   (c:(c4 M:R)/30*(N:R)<=(r:R)/S3*U_c):(0:R) < r:=by
 have:(0:R) < (c4 M:R)/30*N:=by have:=c4_pos M;positivity
 by_contra hle;push Not at hle;rw [le_antisymm hle (cast_nonneg _),zero_div,zero_mul] at c;linarith
private noncomputable def Z0e_box : PLift (
  ∀ {i j w_num m n W rU ki k h16:ℕ}
   (_hm:3<=m) (_hmn:m<=n) (_hN:25000<=m*n) (_S:i<=m*n) (_L:0 < i)
   (_hsq:j=Nat.sqrt i) (d:y5 m n W)
   (_h17:W=(w_num*((m*n)/2))/10000)
   (D:y4) (_v1:D=(true,false)\/D=(true,true))
   (_hrU:(c4 D:ℝ)/30*((m*n:ℕ):ℝ)<=(rU:ℝ)/S3*((U_strip4 m n d.c₁ d.c₂ d.c₃ d.c₄ D).card:ℝ))
   (_F:kg i (ke i w_num (if D=(true,false) then (false,false) else (true,false))) < S3)
   (_h7:(let D_left:=if D=(true,false) then (false,false) else (true,false);
     (if D_left=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) i) < S3)
   (_h3:ksList[ki]?=some k)
   (_hew:(let D_left:=if D=(true,false) then (false,false) else (true,false);
     let rE_left:=ke i w_num D_left;
     let f7_left:=kg i rE_left;
     let ewE_left:=kh i j true D_left rE_left;
     let left_share:=cdiv (cdiv (cdiv (15*S3) j+cdiv (60*S3) i) (c4 D)*rU) S3;
     let lfac:=cdiv (left_share*S3) (S3 - f7_left);
     zipWith (fun ex el=>ex+cdiv (lfac*el) S3) (kh i j true D rU) ewE_left)[ki]?=some h16),
  ∑ v ∈ Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D ∪ Z08 m n d.c₃ d.c₄ D,
     (if hv:v ∈ V_set m n then W_Q (d.σ ⟨v,hv⟩).val else 0) ^ k <=
     (h16:ℝ)/mScale*((U_strip4 m n d.c₁ d.c₂ d.c₃ d.c₄ D).card:ℝ)) :=
  ⟨fun {i j w_num m n W rU ki k h16} hm hmn hN S L hsq d h17 D v1 hrU F h7 h3 hew => by
 set N:=m*n;set D_left:y4:=if D=(true,false) then (false,false) else (true,false);set rE_left:=ke i w_num D_left;set f7_left:=kg i rE_left;set left_share:=cdiv (cdiv (cdiv (15*S3) j+cdiv (60*S3) i) (c4 D)*rU) S3;set lfac:=cdiv (left_share*S3) (S3 - f7_left);have v2:=(kq?_mem h3).1;have U:(0:ℝ) < S3:=ko;have v9:(0:ℝ) < mScale:=by norm_num [mScale]
 have hm0:0 < m:=(by omega);have hki_lt:ki < ksList.length:=by
   by_contra hge;rw [List.getElem?_eq_none (le_of_not_lt hge)] at h3;cases h3
 have J:(kh i j true D rU)[ki]?=some (ewMaskNat dpTblLit i j true D rU k):=by
   dsimp [kh];rw [getElem?_map,h3];rfl
 have Y:(kh i j true D_left rE_left)[ki]?=some (ewMaskNat dpTblLit i j true D_left rE_left k):=by
   dsimp [kh];rw [getElem?_map,h3];rfl
 set ex0:=ewMaskNat dpTblLit i j true D rU k;set B:=ewMaskNat dpTblLit i j true D_left rE_left k;have h11:h16=ex0+cdiv (lfac*B) S3:=by
   dsimp only at hew;rw [List.getElem?_zipWith,J,Y] at hew;cases hew;rfl
 have h9:Disjoint (Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D) (Z08 m n d.c₃ d.c₄ D):=by
   refine disjoint_left.mpr fun v h1 h2=>?_
   have hc1:=(mem_filter.mp h1).2;rcases v1 with rfl | rfl
   . dsimp [Z08] at h2;have hc2:=(mem_filter.mp h2).2;dsimp [Z07,stripVStart] at hc1;omega
   . dsimp [Z08] at h2;have hc2:=(mem_filter.mp h2).2;dsimp [Z07,stripVStart] at hc1;omega
 rw [Finset.sum_union h9,h11,cast_add,add_div,add_mul];have v5:=Z0b hsq L S hN rfl d D hrU h3 J;refine add_le_add v5 ?_;let K:Fin m × Fin n->ℕ:=fun v=>if hv:v ∈ V_set m n then (d.σ ⟨v,hv⟩).val else 0
 set U_c:=((U_strip4 m n d.c₁ d.c₂ d.c₃ d.c₄ D).card:ℝ);set I:=((E'_class4 N d.E_safe D_left).card:ℝ);let w:=(E'_class4 N d.E_safe D_left).filter (fun e=>¬ 7 ∣ e)
 have u:E'_class4 N d.E_safe D_left ⊆ parityClass4 N false D_left:=by
   dsimp [E'_class4];split_ifs <;> [exact sdiff_subset;exact fun _ h=>h]
 have v6:=kx hN S L d.hE_sub (d.hE_card.trans h17) D_left h7;have hf7:=Z00 S L u (cast_nonneg _) v6;have T:(w.card:ℝ)>=((S3 - f7_left:ℕ):ℝ)/S3*I:=by
   have hsp:=Z02 (E'_class4 N d.E_safe D_left) (fun e=>7 ∣ e)
   have h1:w.card=(E'_class4 N d.E_safe D_left).card - ((E'_class4 N d.E_safe D_left).filter (fun e=>7 ∣ e)).card:=by
     dsimp only [w];omega
   rw [h1,cast_sub (card_filter_le _ _),cast_sub F.le];rw [show ((S3:ℝ) - f7_left)/S3*I=I - f7_left/S3*I by rw [sub_div,div_self U.ne',sub_mul,one_mul]];linarith
 have H:(0:ℝ) < I:=Z0c (by omega:0 < N) (cast_nonneg _) v6;have h6:(0:ℝ) < w.card:=lt_of_lt_of_le (mul_pos (div_pos (by exact_mod_cast Nat.sub_pos_of_lt F) U) H) T;have h5:∑ e ∈ w,(W_Q e) ^ k<=(B:ℝ)/mScale*I :=
   ewMaskNat_sound hsq L S hN ((filter_subset _ _).trans u) v2 v6
 have E:∀ {R:Finset ℕ},R ⊆ w->R.card=(Z08 m n d.c₃ d.c₄ D).card ->
     (∀ r ∈ R,∀ e ∈ w \ R,W_Q r<=W_Q e) ->
     (∀ v,(hv:v ∈ V_set m n)->v ∈ Z08 m n d.c₃ d.c₄ D->(d.σ ⟨v,hv⟩).val ∈ R) ->
     ∑ v ∈ Z08 m n d.c₃ d.c₄ D,(if hv:v ∈ V_set m n then W_Q (d.σ ⟨v,hv⟩).val else 0) ^ k <=
       ((cdiv (lfac*B) S3:ℕ):ℝ)/mScale*U_c:=fun {R} A q y h14=>by
   have G:∀ {v},v ∈ Z08 m n d.c₃ d.c₄ D->v ∈ V_set m n:=fun {v} hv=>by
     rcases v1 with rfl | rfl <;> dsimp [Z08] at hv <;> exact (mem_filter.mp hv).1
   have hinjL:Set.InjOn K (Z08 m n d.c₃ d.c₄ D):=fun v₁ hv1 v₂ hv2 v8=>by
     dsimp [K] at v8;rw [dif_pos (G hv1),dif_pos (G hv2)] at v8;exact congrArg Subtype.val (d.σ.injective (Subtype.ext v8))
   have himgR:(Z08 m n d.c₃ d.c₄ D).image K ⊆ R:=fun e he=>by
     rcases mem_image.mp he with ⟨v,hv,rfl⟩;dsimp [K];rw [dif_pos (G hv)];exact h14 v (G hv) hv
   have v4:∑ v ∈ Z08 m n d.c₃ d.c₄ D,(if hv:v ∈ V_set m n then W_Q (d.σ ⟨v,hv⟩).val else 0) ^ k<=∑ r ∈ R,(W_Q r) ^ k:=by
     have h0a:∑ v ∈ Z08 m n d.c₃ d.c₄ D,(if hv:v ∈ V_set m n then W_Q (d.σ ⟨v,hv⟩).val else 0) ^ k =
         ∑ v ∈ Z08 m n d.c₃ d.c₄ D,(W_Q (K v)) ^ k :=
       sum_congr rfl fun v hv=>by simp only [K,dif_pos (G hv)]
     rw [h0a,(Finset.sum_image (f:=fun e=>(W_Q e) ^ k) (g:=K) hinjL).symm]
     exact sum_le_sum_of_subset_of_nonneg himgR (fun r _ _=>pow_nonneg (Z0a r) k)
   let g:ℝ->ℝ:=fun x=>(max 0 x) ^ k
   have Z:=sum_smallest_k_le A W_Q y g (fun _ _ h=>pow_le_pow_left₀ (le_max_left 0 _) (max_le_max_left 0 h) k)
   simp only [g,max_eq_right (Z0a _)] at Z;have Q:(R.card:ℝ)<=(left_share:ℝ)/S3*U_c:=by
     have v7:(Z08 m n d.c₃ d.c₄ D).card<=m/2+1:=by
       have:=d.h00_lo;have:=d.h00_hi;have:=d.h10_lo;have:=d.h10_hi;have:=d.h11_lo;have:=d.h11_hi;rcases v1 with rfl | rfl <;> dsimp [Z08]
       . have h:=card_V_slice_le_half_add (n:=n) hm0 (by omega:d.c₃ - m<=d.c₃) (by omega);rwa [Nat.sub_sub_self (by omega)] at h
       . have h:=card_V_slice_le_half_add (n:=n) hm0 (by omega:d.c₄ - m<=d.c₄) (by omega);rwa [Nat.sub_sub_self (by omega)] at h
     have hm2:((m/2:ℕ):ℝ)<=(m:ℝ)/2:=(by rw [le_div_iff₀ (by norm_num)];exact_mod_cast div_mul_le_self m 2);have h1:(R.card:ℝ)<=((m/2:ℕ):ℝ)+1:=by exact_mod_cast q.trans_le v7
     exact Z05 hmn S L hsq d D hrU R.card (by linarith)
   have h8:∑ r ∈ R,(W_Q r) ^ k<=(R.card:ℝ)/(w.card:ℝ)*∑ e ∈ w,(W_Q e) ^ k:=by
     rw [div_mul_eq_mul_div,le_div_iff₀ h6,mul_comm];exact Z
   have v3:(left_share:ℝ)/S3/(((S3 - f7_left:ℕ):ℝ)/S3)<=(lfac:ℝ)/S3:=by
     have hs_ne:((S3 - f7_left:ℕ):ℝ)≠0:=(by exact_mod_cast (by omega:S3 - f7_left≠0));rw [show (left_share:ℝ)/S3/(((S3 - f7_left:ℕ):ℝ)/S3)=(((left_share*S3:ℕ):ℝ)/((S3 - f7_left:ℕ):ℝ))/S3 by
       rw [cast_mul];field_simp [U.ne',hs_ne]]
     exact y0 (cdiv_ge (Nat.sub_pos_of_lt F)) U.le
   have h15:(R.card:ℝ)*∑ e ∈ w,(W_Q e) ^ k<=((left_share:ℝ)/S3*U_c)*((B:ℝ)/mScale*I) :=
     mul_le_mul Q h5 (sum_nonneg fun _ _=>pow_nonneg (Z0a _) _)
       (mul_nonneg (div_nonneg (cast_nonneg _) U.le) (cast_nonneg _))
   have h4:0 < ((S3 - f7_left:ℕ):ℝ)/S3*I:=mul_pos (div_pos (by exact_mod_cast Nat.sub_pos_of_lt F) U) H;have h13:0<=((left_share:ℝ)/S3*U_c)*((B:ℝ)/mScale*I) :=
     mul_nonneg (mul_nonneg (div_nonneg (cast_nonneg _) U.le) (cast_nonneg _))
       (mul_nonneg (div_nonneg (cast_nonneg _) v9.le) (cast_nonneg _))
   have h10:(R.card:ℝ)/(w.card:ℝ)*∑ e ∈ w,(W_Q e) ^ k<=((lfac:ℝ)/S3)*((B:ℝ)/mScale*U_c):=calc
     _=(R.card:ℝ)*(∑ e ∈ w,(W_Q e) ^ k)/(w.card:ℝ):=by ring
     _<=((left_share:ℝ)/S3*U_c)*((B:ℝ)/mScale*I)/(((S3 - f7_left:ℕ):ℝ)/S3*I) :=
         div_le_div₀ h13 h15 h4 T
     _=((left_share:ℝ)/S3/(((S3 - f7_left:ℕ):ℝ)/S3))*((B:ℝ)/mScale*U_c):=by
         field_simp [H.ne']
     _<=((lfac:ℝ)/S3)*((B:ℝ)/mScale*U_c) :=
         y2 v3 (mul_nonneg (div_nonneg (cast_nonneg _) v9.le) (cast_nonneg _))
   have h12:((lfac:ℝ)/S3)*((B:ℝ)/mScale*U_c)<=((cdiv (lfac*B) S3:ℕ):ℝ)/mScale*U_c:=by
     rw [show ((lfac:ℝ)/S3)*((B:ℝ)/mScale*U_c)=(((lfac*B:ℕ):ℝ)/S3)/mScale*U_c by rw [cast_mul];ring];exact y2 (y0 (cdiv_ge (by exact_mod_cast ko)) v9.le) (cast_nonneg _)
   exact v4.trans (h8.trans (h10.trans h12))
 rcases v1 with rfl | rfl
 . obtain ⟨R,A,q,y,P⟩:=d.hR00;exact E A (by rw [q];dsimp [Z08]) y (fun v hv hm=>P v hv (mem_filter.mp hm).2.1 (mem_filter.mp hm).2.2)
 . obtain ⟨R,A,q,y,P⟩:=d.hR10;exact E A (by rw [q];dsimp [Z08]) y (fun v hv hm=>P v hv (mem_filter.mp hm).2.1 (mem_filter.mp hm).2.2)⟩
lemma Z0e {i j w_num m n W rU ki k h16:ℕ}
   (hm:3<=m) (hmn:m<=n) (hN:25000<=m*n) (S:i<=m*n) (L:0 < i)
   (hsq:j=Nat.sqrt i) (d:y5 m n W)
   (h17:W=(w_num*((m*n)/2))/10000)
   (D:y4) (v1:D=(true,false)\/D=(true,true))
   (hrU:(c4 D:ℝ)/30*((m*n:ℕ):ℝ)<=(rU:ℝ)/S3*((U_strip4 m n d.c₁ d.c₂ d.c₃ d.c₄ D).card:ℝ))
   (F:kg i (ke i w_num (if D=(true,false) then (false,false) else (true,false))) < S3)
   (h7:(let D_left:=if D=(true,false) then (false,false) else (true,false);
     (if D_left=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) i) < S3)
   (h3:ksList[ki]?=some k)
   (hew:(let D_left:=if D=(true,false) then (false,false) else (true,false);
     let rE_left:=ke i w_num D_left;
     let f7_left:=kg i rE_left;
     let ewE_left:=kh i j true D_left rE_left;
     let left_share:=cdiv (cdiv (cdiv (15*S3) j+cdiv (60*S3) i) (c4 D)*rU) S3;
     let lfac:=cdiv (left_share*S3) (S3 - f7_left);
     zipWith (fun ex el=>ex+cdiv (lfac*el) S3) (kh i j true D rU) ewE_left)[ki]?=some h16) : ∑ v ∈ Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D ∪ Z08 m n d.c₃ d.c₄ D,
     (if hv:v ∈ V_set m n then W_Q (d.σ ⟨v,hv⟩).val else 0) ^ k <=
     (h16:ℝ)/mScale*((U_strip4 m n d.c₁ d.c₂ d.c₃ d.c₄ D).card:ℝ) := @Z0e_box.down i j w_num m n W rU ki k h16 hm hmn hN S L hsq d h17 D v1 hrU F h7 h3 hew
def chkP : ℕ → ℕ → List ℕ → Bool
 | 0, _, _ => true
 | f+1, p, [] => ([2,3,5,7,11,13,17,19,23,29,31].any (fun d => decide (d < p) && (p % d == 0))) && chkP f (p+1) []
 | f+1, p, q :: qs => if p == q then chkP f (p+1) qs else ([2,3,5,7,11,13,17,19,23,29,31].any (fun d => decide (d < p) && (p % d == 0))) && chkP f (p+1) (q :: qs)
private lemma chkP_comp {p:ℕ} (hpr:Nat.Prime p) (hc:([2,3,5,7,11,13,17,19,23,29,31].any (fun d => decide (d < p) && (p % d == 0)))=true):False:=by
 rcases List.any_eq_true.mp hc with ⟨d,hd,hcond⟩
 simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hcond
 have hd2:2<=d:=by simp only [List.mem_cons,List.not_mem_nil,or_false] at hd;rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
 rcases hpr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hcond.2) with h|h <;> omega
lemma chkP_sound : ∀ f p qs, chkP f p qs = true → ∀ x, p <= x → x < p + f → Nat.Prime x → x ∈ qs
 | 0, _, _, _, _, h1, h2, _ => by omega
 | f+1, p, [], h, x, h1, h2, hpr => by
   dsimp only [chkP] at h;rcases Bool.and_eq_true_iff.mp h with ⟨hc,hr⟩
   by_cases hxp:x=p
   . exact False.elim (chkP_comp (hxp ▸ hpr) hc)
   . exact chkP_sound f (p+1) [] hr x (by omega) (by omega) hpr
 | f+1, p, q :: qs, h, x, h1, h2, hpr => by
   dsimp only [chkP] at h;split_ifs at h with hpq
   . have hpeq:p=q:=beq_iff_eq.mp hpq
     by_cases hxp:x=p
     . exact hxp ▸ hpeq ▸ List.mem_cons_self
     . exact List.mem_cons_of_mem q (chkP_sound f (p+1) qs h x (by omega) (by omega) hpr)
   . rcases Bool.and_eq_true_iff.mp h with ⟨hc,hr⟩
     by_cases hxp:x=p
     . exact False.elim (chkP_comp (hxp ▸ hpr) hc)
     . exact chkP_sound f (p+1) (q :: qs) hr x (by omega) (by omega) hpr
private noncomputable def Z0f_box : PLift (chkP 998 11 qs1000 = true) := ⟨by decide +kernel⟩
lemma Z0f : chkP 998 11 qs1000 = true := Z0f_box.down
lemma Z0g {p:ℕ} (i:Nat.Prime p) (h11:11<=p) :
   p ∈ qs1000.toFinset\/1009<=p:=by
 by_cases h1008:p<=1008
 . exact Or.inl (List.mem_toFinset.mpr (chkP_sound 998 11 qs1000 Z0f p h11 (by omega) i))
 . exact Or.inr (by omega)
lemma Z0h {p:ℕ} (d:Nat.Prime p) (h11:11<=p):Nat.Coprime p 30:=by
 refine d.coprime_iff_not_dvd.mpr fun e=>?_
 have c:p ∣ 2*(3*5):=e;rcases d.dvd_mul.mp c with h2 | h35
 . exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
 . rcases d.dvd_mul.mp h35 with h3 | h5
   . exact absurd (Nat.le_of_dvd (by decide) h3) (by omega)
   . exact absurd (Nat.le_of_dvd (by decide) h5) (by omega)
noncomputable def Z0i (d c h e:ℕ):R :=
 ((cdiv ((c - 1)*e) 1009:ℕ):R)/S3 +
   ((h+c - 1:ℕ):R)*((cdiv (30*e) d:ℕ):R)/S3
lemma Z0j (d c h e:ℕ) :
   ((4*(cdiv ((c - 1)*e) 1009+(h+c - 1)*cdiv (30*e) d):ℕ):R)/S3 =
     4*Z0i d c h e:=by
 dsimp [Z0i];rw [cast_mul,Nat.cast_ofNat,cast_add,cast_mul];ring
lemma Z0k (e c h i:ℕ):0<=Z0i e c h i:=by
 have d:(0:R)<=S3:=ko.le;dsimp [Z0i];exact add_nonneg (div_nonneg (cast_nonneg _) d)
   (div_nonneg (mul_nonneg (cast_nonneg _) (cast_nonneg _)) d)
private noncomputable def Z0l_box : PLift (
  ∀ {j N Q i rq k:ℕ}
   (_hNlo0:0 < j) (_hNlo:j<=N) (_h10:N<=Q)
   (_D:Q < 1009 ^ i) (_hrq:Q < (qs1000.take (rq+1)).prod)
   {isOdd:Bool} {M M_other:y4} {S:Finset ℕ}
   (_hS:S ⊆ parityClass4 N isOdd M)
   (_F:!(M.1 && M_other.1) && !(M.2 && M_other.2)=true)
   {x:ℕ} (_hx1:1<=x) (_hxN:x<=N)
   (_Z:x % 2=(if isOdd then 0 else 1)) (_G:maskOf4 x=M_other)
   (_h7:¬ 7 ∣ x\/∀ y ∈ S,¬ 7 ∣ y)
   {d:R} (_hUc:0<=d)
   (_hrM:(c4 M:R)/30*(N:R)<=(k:R)/S3*d),
  ((S.filter (fun y=>¬ Nat.Coprime y x)).card:R) <=
     ((k:R)/S3*W_Q x+Z0i j i rq k)*d) :=
  ⟨fun {j N Q i rq k} hNlo0 hNlo h10 D hrq {isOdd} {M M_other} {S} hS F {x} hx1 hxN Z G h7 {d} hUc hrM => by
 have hS3:(0:R) < S3:=ko;obtain ⟨h9,u⟩:∃ s:Finset ℕ,s=qs1000.toFinset:=⟨qs1000.toFinset,rfl⟩;let e:=h9.filter (fun q=>q ∣ x)
 let c:=x.primeFactors.filter (fun p=>1009<=p)
 have L:S.filter (fun y=>¬ Nat.Coprime y x) ⊆
     (e.biUnion (fun q=>S.filter (fun y=>q ∣ y))) ∪
     (c.biUnion (fun p=>S.filter (fun y=>p ∣ y))):=by
   intro y hy;have h4:=(mem_filter.mp hy).1;have hnc:=(mem_filter.mp hy).2;have hyP:=mem_filter.mp (hS h4);have A:y % 2=(if isOdd then 1 else 0)/\maskOf4 y=M:=by
     have h:=hyP.2;simp only [Bool.and_eq_true,beq_iff_eq] at h;exact ⟨h.1,h.2⟩
   have Y:Nat.gcd y x≠1:=fun h=>hnc h
   let p:=(Nat.gcd y x).minFac;have B:Nat.Prime p:=Nat.minFac_prime Y;have hpg:p ∣ Nat.gcd y x:=Nat.minFac_dvd _;have v:p ∣ y:=hpg.trans (Nat.gcd_dvd_left y x);have w:p ∣ x:=hpg.trans (Nat.gcd_dvd_right y x);have hp2:p≠2:=fun h2=>by
     rw [h2] at v w
     have:=Nat.mod_eq_zero_of_dvd v;have:=Nat.mod_eq_zero_of_dvd w;have hyo:=A.1;cases isOdd <;> simp only [↓reduceIte,Bool.false_eq_true] at hyo Z <;> omega
   have hp3:p≠3:=fun h3=>by
     rw [h3] at v w;have hd3y:y % 3=0:=Nat.mod_eq_zero_of_dvd v;have hd3x:x % 3=0:=Nat.mod_eq_zero_of_dvd w;have hm1:M.1=true:=by rw [← A.2];simp [maskOf4,hd3y]
     have hm2:M_other.1=true:=(by rw [← G];simp [maskOf4,hd3x]);simp [hm1,hm2] at F
   have hp5:p≠5:=fun h5=>by
     rw [h5] at v w;have hd5y:y % 5=0:=Nat.mod_eq_zero_of_dvd v;have hd5x:x % 5=0:=Nat.mod_eq_zero_of_dvd w;have hm1:M.2=true:=by rw [← A.2];simp [maskOf4,hd5y]
     have hm2:M_other.2=true:=(by rw [← G];simp [maskOf4,hd5x]);simp [hm1,hm2] at F
   have hp7:p≠7:=fun h7e=>by
     rw [h7e] at v w;rcases h7 with hnx | hny
     . exact hnx w
     . exact hny y h4 v
   have hp11:11<=p:=by
     by_contra hlt;have:=B.two_le;rcases (show p=2\/p=3\/p=5\/p=7\/p=4\/p=6\/p=8\/p=9\/p=10 by omega) with
       h | h | h | h | h | h | h | h | h <;>
       first | exact hp2 h | exact hp3 h | exact hp5 h | exact hp7 h | exact absurd (h ▸ B) (by decide)
   have h8:x≠0:=by omega
   match Z0g B hp11 with
   | Or.inl hqs =>
     refine Finset.mem_union_left _ (mem_biUnion.mpr ⟨p,?_,mem_filter.mpr ⟨h4,v⟩⟩);exact mem_filter.mpr ⟨u.symm ▸ hqs,w⟩
   | Or.inr htail =>
     refine Finset.mem_union_right _ (mem_biUnion.mpr ⟨p,?_,mem_filter.mpr ⟨h4,v⟩⟩);exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨B,w,h8⟩,htail⟩
 have H:((S.filter (fun y=>¬ Nat.Coprime y x)).card:R) <=
     (∑ q ∈ e,((S.filter (fun y=>q ∣ y)).card:R)) +
     (∑ p ∈ c,((S.filter (fun y=>p ∣ y)).card:R)):=by
   have h1:=(card_le_card L).trans (card_union_le _ _);have h2:=card_biUnion_le (s:=e) (t:=fun q=>S.filter (fun y=>q ∣ y))
   have h3:=card_biUnion_le (s:=c) (t:=fun p=>S.filter (fun y=>p ∣ y))
   exact_mod_cast h1.trans (add_le_add h2 h3)
 have h30_term:=k0 M hNlo0 hNlo hUc hrM;have I:∀ {p:ℕ},11<=p->Nat.Prime p ->
     ((S.filter (fun y=>p ∣ y)).card:R)<=(c4 M:R)/30*(N:R)/(p:R)+((cdiv (30*k) j:ℕ):R)/S3*d:=fun {p} h11 hpr=>by
   have hcrt:=(abs_le.mp (crt_div_class_card4 N p (by omega) (Z0h hpr h11) isOdd M)).2;have hf:((S.filter (fun y=>p ∣ y)).card:R)<=(((parityClass4 N isOdd M).filter (fun y=>p ∣ y)).card:R):=by
     exact_mod_cast card_le_card (filter_subset_filter _ hS)
   linarith
 have P:∑ q ∈ e,((S.filter (fun y=>q ∣ y)).card:R) <=
     (k:R)/S3*W_Q x*d+(e.card:R)*((cdiv (30*k) j:ℕ):R)/S3*d:=by
   have W:∀ q ∈ e,((S.filter (fun y=>q ∣ y)).card:R) <=
       ((k:R)/S3*d)/(q:R)+((cdiv (30*k) j:ℕ):R)/S3*d:=fun q hq=>by
     have hqp:=qs1000_primes q (List.mem_toFinset.mp (u ▸ (mem_filter.mp hq).1));have hqpos:(0:R) < q:=by exact_mod_cast (by omega:0 < q)
     linarith [I hqp.2.1 hqp.1,show (c4 M:R)/30*(N:R)/(q:R)<=((k:R)/S3*d)/(q:R) by gcongr]
   have T:=sum_le_sum W;rw [sum_add_distrib,sum_const,nsmul_eq_mul] at T;have h6:∑ q ∈ e,(1:R)/(q:R)=W_Q x:=by dsimp [W_Q,e];rw [sum_filter,← u]
   have hsum2:∑ q ∈ e,((k:R)/S3*d)/(q:R)=((k:R)/S3*d)*W_Q x:=by
     rw [← h6,mul_sum];exact sum_congr rfl fun _ _=>by ring
   rw [hsum2] at T;linarith [show ((k:R)/S3*d)*W_Q x=(k:R)/S3*W_Q x*d by ring,
     show (e.card:R)*(((cdiv (30*k) j:ℕ):R)/S3*d) =
       (e.card:R)*((cdiv (30*k) j:ℕ):R)/S3*d by ring]
 have E:∑ p ∈ c,((S.filter (fun y=>p ∣ y)).card:R) <=
     ((c.card:R)*((k:R)/1009/S3) +
       (c.card:R)*((cdiv (30*k) j:ℕ):R)/S3)*d:=by
   have W:∀ p ∈ c,((S.filter (fun y=>p ∣ y)).card:R) <=
       ((k:R)/1009/S3+((cdiv (30*k) j:ℕ):R)/S3)*d:=fun p hp=>by
     have hpf:=mem_filter.mp hp;have hp1009:(1009:R)<=p:=by exact_mod_cast hpf.2
     have hdiv_1009:(c4 M:R)/30*(N:R)/(p:R)<=((k:R)/1009/S3)*d:=calc
       _<=(c4 M:R)/30*(N:R)/1009:=by gcongr
       _<=((k:R)/S3*d)/1009:=by gcongr
       _=_:=by ring
     linarith [I (by omega:11<=p) (Nat.mem_primeFactors.mp hpf.1).1,
       show ((k:R)/1009/S3+((cdiv (30*k) j:ℕ):R)/S3)*d =
         (k:R)/1009/S3*d+((cdiv (30*k) j:ℕ):R)/S3*d by ring]
   have hsum:=(sum_le_sum W).trans (le_of_eq (by rw [sum_const,nsmul_eq_mul]));linarith [show (c.card:R)*(((k:R)/1009/S3+((cdiv (30*k) j:ℕ):R)/S3)*d) =
     ((c.card:R)*((k:R)/1009/S3)+(c.card:R)*((cdiv (30*k) j:ℕ):R)/S3)*d by ring]
 have hqs_c:e.card<=rq:=(by dsimp only [e];rw [u];exact qs1000_dvd_count_le hx1 (hxN.trans h10) hrq);have U:c.card<=i - 1:=tail_ge1009_le hx1 (hxN.trans h10) D;have J:(c.card:R)*((k:R)/1009/S3)<=((cdiv ((i - 1)*k) 1009:ℕ):R)/S3:=by
   have htc:(c.card:R)<=(i - 1:ℕ):=(by exact_mod_cast U);have h1:(c.card:R)*((k:R)/1009/S3)<=(((i - 1:ℕ):R)*(k:R)/1009)/S3 :=
     (y2 htc (by positivity)).trans_eq (by ring)
   have h2:(((i - 1:ℕ):R)*(k:R)/1009)<=(cdiv ((i - 1)*k) 1009:R):=by
     convert cdiv_ge (a:=(i - 1)*k) (by norm_num:0 < 1009) using 2;rw [cast_mul];push_cast;rfl
   exact h1.trans (y0 h2 hS3.le)
 have hr_tail1:1<=i:=Nat.pos_of_ne_zero fun hr0=>by rw [hr0,pow_zero] at D;omega
 have hsum_cnt:((e.card:R)+(c.card:R))<=((rq+i - 1:ℕ):R):=by
   exact_mod_cast (by omega:e.card+c.card<=rq+i - 1)
 have hcd_nn:(0:R)<=((cdiv (30*k) j:ℕ):R)/S3:=(by positivity);have K:((e.card:R)+(c.card:R))*(((cdiv (30*k) j:ℕ):R)/S3) <=
     ((rq+i - 1:ℕ):R)*((cdiv (30*k) j:ℕ):R)/S3:=by
   calc _<=((rq+i - 1:ℕ):R)*(((cdiv (30*k) j:ℕ):R)/S3):=by gcongr
     _=_:=by ring
 calc ((S.filter (fun y=>¬ Nat.Coprime y x)).card:R)
     <= (∑ q ∈ e,((S.filter (fun y=>q ∣ y)).card:R)) +
         (∑ p ∈ c,((S.filter (fun y=>p ∣ y)).card:R)):=H
   _<=((k:R)/S3*W_Q x+(c.card:R)*((k:R)/1009/S3) +
         ((e.card:R)+(c.card:R))*(((cdiv (30*k) j:ℕ):R)/S3))*d:=by
       have hcomb_eq:(k:R)/S3*W_Q x*d+(e.card:R)*((cdiv (30*k) j:ℕ):R)/S3*d +
           ((c.card:R)*((k:R)/1009/S3)+(c.card:R)*((cdiv (30*k) j:ℕ):R)/S3)*d =
           ((k:R)/S3*W_Q x+(c.card:R)*((k:R)/1009/S3) +
             ((e.card:R)+(c.card:R))*(((cdiv (30*k) j:ℕ):R)/S3))*d:=by ring
       linarith [P,E]
   _<=((k:R)/S3*W_Q x+Z0i j i rq k)*d:=by
       dsimp [Z0i];exact y2 (by linarith [J,K]) hUc⟩
lemma Z0l {j N Q i rq k:ℕ}
   (hNlo0:0 < j) (hNlo:j<=N) (h10:N<=Q)
   (D:Q < 1009 ^ i) (hrq:Q < (qs1000.take (rq+1)).prod)
   {isOdd:Bool} {M M_other:y4} {S:Finset ℕ}
   (hS:S ⊆ parityClass4 N isOdd M)
   (F:!(M.1 && M_other.1) && !(M.2 && M_other.2)=true)
   {x:ℕ} (hx1:1<=x) (hxN:x<=N)
   (Z:x % 2=(if isOdd then 0 else 1)) (G:maskOf4 x=M_other)
   (h7:¬ 7 ∣ x\/∀ y ∈ S,¬ 7 ∣ y)
   {d:R} (hUc:0<=d)
   (hrM:(c4 M:R)/30*(N:R)<=(k:R)/S3*d) : ((S.filter (fun y=>¬ Nat.Coprime y x)).card:R) <=
     ((k:R)/S3*W_Q x+Z0i j i rq k)*d := @Z0l_box.down j N Q i rq k hNlo0 hNlo h10 D hrq isOdd M M_other S hS F x hx1 hxN Z G h7 d hUc hrM
lemma Z0m {e m n W H:ℕ} (hN:25000<=m*n) (k:e<=m*n) (i:0 < e)
   (L:y5 m n W) (A:y4) (D:y4) (u:D=(false,true)\/D=(false,false))
   {d:Finset ℕ}
   (Z:(c4 A:R)/30*((m*n:ℕ):R)<=(H:R)/S3*((O'_class4 (m*n) d A).card:R))
   {v:Fin m × Fin n} (Y:v ∈ Z09 m n L.c₁ L.c₂ D) :
   ∃ hvV:v ∈ V_set m n,
     ∀ T_sub ⊆ O'_class4 (m*n) d A,
       ((T_sub.filter (fun y=>¬ Nat.Coprime y (L.σ ⟨v,hvV⟩).val)).card:R) <=
         ((cdiv (32*H) e+cdiv (30*H) e:ℕ):R)/S3 *
           ((O'_class4 (m*n) d A).card:R):=by
 set N:=m*n;have v2:(0:R) < S3:=ko;have hvV:v ∈ V_set m n:=by
   rcases u with rfl | rfl <;> dsimp [Z09] at Y <;> exact (mem_filter.mp Y).1
 refine ⟨hvV,fun T_sub F=>?_⟩
 have P:(L.σ ⟨v,hvV⟩).val ∈ E_wild4_hi N:=by
   apply L.hV_border v hvV;rcases u with rfl | rfl <;> dsimp [Z09] at Y
   . exact Or.inl (mem_filter.mp Y).2
   . exact Or.inr (mem_filter.mp Y).2
 rcases mem_image.mp P with ⟨p,h4,J⟩;rcases mem_filter.mp h4 with ⟨_,q,G⟩;have h6:11<=p:=by dsimp [N] at G;omega
 have h7:Nat.Coprime p 30:=Z0h q h6;have j:T_sub.filter (fun y=>¬ Nat.Coprime y (L.σ ⟨v,hvV⟩).val) ⊆
     (O'_class4 N d A).filter (fun y=>p ∣ y):=by
   intro y hy;rcases mem_filter.mp hy with ⟨h8,v3⟩;have B:=F h8;have h9:y ∈ parityClass4 N true A:=by
     dsimp [O'_class4] at B;split_ifs at B
     . exact (mem_sdiff.mp B).1
     . exact B
   have hy_odd:y % 2=1:=by
     have:=(mem_filter.mp h9).2;simp only [Bool.and_eq_true,beq_iff_eq] at this;exact this.1
   have K:Nat.Coprime y 2:=Nat.Coprime.symm ((by decide:Nat.Prime 2).coprime_iff_not_dvd.mpr (by omega));have w:¬ Nat.Coprime y (2*p):=by rw [J];exact v3
   rw [coprime_mul_iff_right] at w;have Q:¬ Nat.Coprime y p:=fun h=>w ⟨K,h⟩
   exact mem_filter.mpr ⟨B,q.dvd_iff_not_coprime.mpr (fun h=>Q h.symm)⟩
 have E:O'_class4 N d A ⊆ parityClass4 N true A:=by
   dsimp [O'_class4];split_ifs <;> [exact sdiff_subset;exact (fun _ h=>h)]
 have hle1:((T_sub.filter (fun y=>¬ Nat.Coprime y (L.σ ⟨v,hvV⟩).val)).card:R) <=
     (((parityClass4 N true A).filter (fun y=>p ∣ y)).card:R) :=
   by exact_mod_cast (card_le_card j).trans (card_le_card (filter_subset_filter _ E))
 have hcrt:=(abs_le.mp (crt_div_class_card4 N p (by omega) h7 true A)).2;have T:(0:R)<=(O'_class4 N d A).card:=cast_nonneg _;have I:(e:R)<=N:=by exact_mod_cast k
 have x:(0:R) < (N:R):=(by exact_mod_cast (lt_of_lt_of_le i k));have h1:(c4 A:R)/30*(N:R)/(p:R)<=((cdiv (32*H) e:ℕ):R)/S3*((O'_class4 N d A).card:R):=by
   have S:(N:R)/32<=(p:R):=(by rw [div_le_iff₀ (by norm_num)];exact_mod_cast (by linarith [G]:N<=p*32));have v1:=cdiv_ge (a:=32*H) i;have h3:(N:R)≠0:=x.ne';have h5:(c4 A:R)/30*(N:R)/(p:R)<=(32:R)/(N:R)*((c4 A:R)/30*(N:R)) :=
     (y1 (by positivity) (div_pos x (by norm_num)) S).trans_eq (by field_simp [h3])
   have U:(32:R)/(N:R)<=(32:R)/(e:R) :=
     y1 (by norm_num) (by exact_mod_cast i) I
   calc _<=(32:R)/(N:R)*((c4 A:R)/30*(N:R)):=h5
     _<=(32:R)/(e:R)*((H:R)/S3*((O'_class4 N d A).card:R)):=mul_le_mul U Z (by positivity) (by positivity)
     _=(((32*H:ℕ):R)/(e:R))/S3*((O'_class4 N d A).card:R):=by rw [cast_mul];ring
     _<=_:=y2 (y0 v1 v2.le) T
 have h2:(c4 A:R)<=((cdiv (30*H) e:ℕ):R)/S3*((O'_class4 N d A).card:R) :=
   k0 A i k T Z
 rw [cast_add,add_div,add_mul];linarith
lemma Z0n {A D:y4} (h:compatible4 A D=true) (c:D.1=true) :
   compatible4 A (if D=(true,false) then (false,false) else (true,false))=true:=by
 rcases A with ⟨d,j⟩;rcases D with ⟨i,e⟩;revert h c;cases d <;> cases j <;> cases i <;> cases e <;> decide
lemma Z0o {N:ℕ} {e:ℕ} (j:e ∈ E_wild4_hi N) (i:25000<=N) :
   e ∈ evenLabels N/\maskOf4 e=(false,false):=by
 have c:=mem_filter.mp (E_wild4_subset i (E_wild4_hi_subset (by omega) j));have h:=mem_Icc.mp c.1;have d:=c.2;simp only [Bool.and_eq_true,beq_iff_eq] at d;exact ⟨mem_evenLabels.mpr ⟨h.1,h.2,d.1⟩,d.2⟩
lemma Z0p {m n c₁ c₂ c₃ c₄:ℕ} (D:y4) :
   U_strip4 m n c₁ c₂ c₃ c₄ D ⊆ U_set m n:=by
 rcases D with ⟨⟨⟩,⟨⟩⟩ <;> intro _ h <;> exact (mem_filter.mp h).1
lemma Z0q {m n W:ℕ} (d:y5 m n W) (D:y4) :
   (∀ u ∈ U_strip4 m n d.c₁ d.c₂ d.c₃ d.c₄ D,
     ∀ v,v ∈ V_set m n->gridAdj m n u v ->
       v ∈ Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D\/v ∈ Z09 m n d.c₁ d.c₂ D \/
         (D.1=true/\v ∈ Z08 m n d.c₃ d.c₄ D)) /\
   (∀ u ∈ U_strip4 m n d.c₁ d.c₂ d.c₃ d.c₄ D \
       (if D.1=true then U_slice m n (stripVStart d.c₁ d.c₂ d.c₃ d.c₄ D)
         (stripVStart d.c₁ d.c₂ d.c₃ d.c₄ D+m) else ∅),
     ∀ v,v ∈ V_set m n->gridAdj m n u v ->
       v ∈ Z07 m n d.c₁ d.c₂ d.c₃ d.c₄ D\/v ∈ Z09 m n d.c₁ d.c₂ D) /\
   (∀ u ∈ U_strip4 m n d.c₁ d.c₂ d.c₃ d.c₄ D,
     ((y6 m n u).filter (fun v=>v ∈ Z09 m n d.c₁ d.c₂ D)).card<=2):=by
 have G:=Z01 d D;dsimp only at G;have hc1_safe:=d.hc₁_safe;have h00_lo:=d.h00_lo;have h00_hi:=d.h00_hi;have h10_lo:=d.h10_lo;have h10_hi:=d.h10_hi;have h11_lo:=d.h11_lo;have h11_hi:=d.h11_hi;refine ⟨?_,?_,?_⟩
 . intro u y v h x;have B:=gridAdj_colIdx_diff_le x;have k:=colIdx_lt v;rcases D with ⟨⟨⟩,⟨⟩⟩
   . have e:=(mem_filter.mp y).2;by_cases hv1:colIdx v < d.c₂
     . exact Or.inr (Or.inl (by dsimp [Z09];exact mem_filter.mpr ⟨h,by omega,hv1⟩))
     . exact Or.inl (by dsimp [Z07,stripVStart,stripVEnd];exact mem_filter.mpr ⟨h,le_of_not_lt hv1,by omega⟩)
   . have e:=(mem_filter.mp y).2;by_cases hv1:colIdx v < d.c₁
     . exact Or.inl (by dsimp [Z07,stripVStart,stripVEnd];exact mem_filter.mpr ⟨h,zero_le _,hv1⟩)
     . exact Or.inr (Or.inl (by dsimp [Z09];exact mem_filter.mpr ⟨h,le_of_not_lt hv1,by omega⟩))
   . have e:=(mem_filter.mp y).2;by_cases hv1:colIdx v < d.c₃
     . exact Or.inr (Or.inr ⟨rfl,by dsimp [Z08];exact mem_filter.mpr ⟨h,by omega,hv1⟩⟩)
     . exact Or.inl (by dsimp [Z07,stripVStart,stripVEnd];exact mem_filter.mpr ⟨h,le_of_not_lt hv1,by omega⟩)
   . have e:=(mem_filter.mp y).2;by_cases hv1:colIdx v < d.c₄
     . exact Or.inr (Or.inr ⟨rfl,by dsimp [Z08];exact mem_filter.mpr ⟨h,by omega,hv1⟩⟩)
     . exact Or.inl (by dsimp [Z07,stripVStart,stripVEnd];exact mem_filter.mpr ⟨h,le_of_not_lt hv1,k⟩)
 . intro u y v h x;have B:=gridAdj_colIdx_diff_le x;have k:=colIdx_lt v;rcases mem_sdiff.mp y with ⟨i,w⟩;have j:u ∈ U_set m n:=Z0p D i;rcases D with ⟨⟨⟩,⟨⟩⟩
   . dsimp [U_strip4] at i;have e:=(mem_filter.mp i).2;by_cases hv1:colIdx v < d.c₂
     . exact Or.inr (by dsimp [Z09];exact mem_filter.mpr ⟨h,by omega,hv1⟩)
     . exact Or.inl (by dsimp [Z07,stripVStart,stripVEnd];exact mem_filter.mpr ⟨h,le_of_not_lt hv1,by omega⟩)
   . dsimp [U_strip4] at i;have e:=(mem_filter.mp i).2;by_cases hv1:colIdx v < d.c₁
     . exact Or.inl (by dsimp [Z07,stripVStart,stripVEnd];exact mem_filter.mpr ⟨h,zero_le _,hv1⟩)
     . exact Or.inr (by dsimp [Z09];exact mem_filter.mpr ⟨h,le_of_not_lt hv1,by omega⟩)
   . dsimp [U_strip4] at i;have e:=(mem_filter.mp i).2;have E:d.c₃+m<=colIdx u:=by
       by_contra hlt;apply w;dsimp only [↓reduceIte,stripVStart,U_slice];exact mem_filter.mpr ⟨j,e.1,by omega⟩
     exact Or.inl (by dsimp [Z07,stripVStart,stripVEnd];exact mem_filter.mpr ⟨h,by omega,by omega⟩)
   . dsimp [U_strip4] at i;have e:=(mem_filter.mp i).2;have E:d.c₄+m<=colIdx u:=by
       by_contra hlt;apply w;dsimp only [↓reduceIte,stripVStart,U_slice];exact mem_filter.mpr ⟨j,e.1,by omega⟩
     exact Or.inl (by dsimp [Z07,stripVStart,stripVEnd];exact mem_filter.mpr ⟨h,by omega,k⟩)
 . intro u y;rcases D with ⟨⟨⟩,⟨⟩⟩
   . have e:=(mem_filter.mp y).2;refine (card_le_card fun v F=>?_).trans ((nbrs_cross_le_two u d.c₂).2 e.1)
     rcases mem_filter.mp F with ⟨A,q⟩;dsimp [Z09] at q;exact mem_filter.mpr ⟨A,(mem_filter.mp q).2.2⟩
   . have e:=(mem_filter.mp y).2;refine (card_le_card fun v F=>?_).trans ((nbrs_cross_le_two u d.c₁).1 e.2)
     rcases mem_filter.mp F with ⟨A,q⟩;dsimp [Z09] at q;exact mem_filter.mpr ⟨A,(mem_filter.mp q).2.1⟩
   . simp [Z09]
   . simp [Z09]
lemma Z0r {m n W:ℕ} (K:25000<=m*n) (h:y5 m n W) (D:y4) :
   let d:=stripCut7 h.d01 h.d00 h.d10 h.d11 D
   let bU:=stripUEnd (m*n) h.c₁ h.c₂ h.c₃ h.c₄ m D
   ∀ u ∈ U_slice m n (d+m) bU,
     ∀ v,(hv:v ∈ V_set m n)->gridAdj m n u v ->
       (v ∈ Z07 m n h.c₁ h.c₂ h.c₃ h.c₄ D\/v ∈ Z09 m n h.c₁ h.c₂ D) /\
         ¬ 7 ∣ (h.σ ⟨v,hv⟩).val:=by
 intro d bU u I v x y;have hdiff:=gridAdj_colIdx_diff_le y;have hvlt:=colIdx_lt v;have H:=Z01 h D;dsimp only at H;have hc1_safe:=h.hc₁_safe;have hu_r:=(mem_filter.mp I).2;have j:U_slice m n (d+m) bU ⊆ U_strip4 m n h.c₁ h.c₂ h.c₃ h.c₄ D:=by
   intro w J;rcases mem_filter.mp J with ⟨F,B,G⟩;rcases D with ⟨⟨⟩,⟨⟩⟩ <;>
     . dsimp only [d,bU,U_strip4,stripCut7,stripUEnd] at B G ⊢
       have:=H.1;dsimp only [stripVStart,stripCut7] at this;exact mem_filter.mpr ⟨F,by omega,by omega⟩
 have e:v ∈ Z07 m n h.c₁ h.c₂ h.c₃ h.c₄ D\/v ∈ Z09 m n h.c₁ h.c₂ D:=by
   have E:=(Z0q h D).1 u (j I) v x y;rcases E with B | G | ⟨hD1,h3⟩
   . exact Or.inl B
   . exact Or.inr G
   . exfalso;rcases D with ⟨⟨⟩,⟨⟩⟩ <;> simp at hD1 <;> dsimp [Z08] at h3
     . have i:=(mem_filter.mp h3).2
       have:h.c₃+m<=d:=h.h10_lo;omega
     . have i:=(mem_filter.mp h3).2
       have:h.c₄+m<=d:=h.h11_lo;omega
 refine ⟨e,?_⟩;rcases e with hvs | hvb
 . have i:=(mem_filter.mp hvs).2;dsimp [Z07,stripVStart,stripVEnd] at i;have k:d<=colIdx v:=by omega
   have q:=h.hV_not7 D v x k i.2;exact (mem_filter.mp q).2
 . have A:(h.σ ⟨v,x⟩).val ∈ E_wild4_hi (m*n):=by
     apply h.hV_border v x;rcases D with ⟨⟨⟩,⟨⟩⟩ <;> dsimp [Z09] at hvb
     . exact Or.inr (mem_filter.mp hvb).2
     . exact Or.inl (mem_filter.mp hvb).2
     . simp at hvb
     . simp at hvb
   exact seven_not_dvd_of_E_wild4 K (E_wild4_hi_subset (by omega) A)
lemma Z0s {α:Type*} [DecidableEq α] (U A:Finset α) :
   (U.card:R) - ((U \ (A ∩ U)).card:R)<=((A ∩ U).card:R):=by
 have d:A ∩ U ⊆ U:=Finset.inter_subset_right;have h2:=card_sdiff_of_subset d;have c:(U \ (A ∩ U)).card<=U.card:=card_le_card sdiff_subset;rw [← cast_sub c];exact_mod_cast (by omega:U.card - (U \ (A ∩ U)).card<=(A ∩ U).card)
lemma Z0t {d val:ℕ} {U_c:R} (_hU:0<=U_c) (hnot:¬ val<=d) {c:R} (e:0<=c) :
   ((d - val:ℕ):R)/S3*U_c<=c:=by
 rw [Nat.sub_eq_zero_of_le (by omega),cast_zero,zero_div,zero_mul];exact e
lemma Z0u {m n c₁ c₂:ℕ} {D:y4} (h:¬ (D=(false,true)\/D=(false,false))) :
   Z09 m n c₁ c₂ D=∅:=by
 rcases D with ⟨⟨⟩,⟨⟩⟩ <;> first | exact absurd (.inl rfl) h | exact absurd (.inr rfl) h | rfl
set_option maxHeartbeats 800000 in
open Classical in
private noncomputable def Z0v_box : PLift (
  ∀ {j K N_hi w_num B rq m n W:ℕ}
   (_hm:3<=m) (_hmn:m<=n) (_hN:25000<=m*n) (_h9:j<=m*n) (_hNhi:m*n<=N_hi)
   (_Y:0 < j) (_hsq:K=Nat.sqrt j)
   (_hr_tail:N_hi < 1009 ^ B) (_hrq:N_hi < (qs1000.take (rq+1)).prod)
   (i:y5 m n W) (h6:Finset ℕ)
   (_hO_sub:h6 ⊆ O_wild4 (m*n)) (_hO_card:h6.card=W)
   (_v5:W=(w_num*((m*n)/2))/10000)
   (A D:y4) (_hcomp:compatible4 A D=true)
   (baseCov:List (ℕ × ℕ))
   (_hbaseCov:∀ (idx:ℕ) tc d_cov,baseCov[idx]?=some (tc,d_cov) ->
     130000000<=tc/\d_cov=exactCoverR3 N_hi tc (cdiv (30*S3) j))
   (_h12:((if A=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) j) < S3 /\
     ((if D=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) j +
       (if D=(false,true)\/D=(true,true) then cdiv (60*S3) (c4 D*j)
        else cdiv (cdiv (15*S3) K+cdiv (90*S3) j) (c4 D))) < S3 /\
     (D.1=true ->
       let D_left:=if D=(true,false) then (false,false) else (true,false)
       kg j (ke j w_num D_left) < S3 /\
       ((if D_left=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) j) < S3))
   {d:Finset ℕ} (_h16:d ⊆ O'_class4 (m*n) h6 A)
   {F:Finset (Fin m × Fin n)} (_v6:F ⊆ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D)
   (q:Bool)
   (_v4:q=true->D.1=true)
   (_hnbr_X:∀ u ∈ F,∀ v,v ∈ V_set m n->gridAdj m n u v ->
     v ∈ Z07 m n i.c₁ i.c₂ i.c₃ i.c₄ D\/v ∈ Z09 m n i.c₁ i.c₂ D \/
       (q=true/\v ∈ Z08 m n i.c₃ i.c₄ D))
   (_hnbr_Y:∀ u ∈ F \ (if q=true then
       U_slice m n (stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D) (stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D+m)
     else ∅),∀ v,v ∈ V_set m n->gridAdj m n u v ->
       v ∈ Z07 m n i.c₁ i.c₂ i.c₃ i.c₄ D\/v ∈ Z09 m n i.c₁ i.c₂ D)
   (_h7_safe:(∀ y ∈ d,¬ 7 ∣ y) \/
     (∀ u ∈ F,∀ v,(hv:v ∈ V_set m n)->gridAdj m n u v->¬ 7 ∣ (i.σ ⟨v,hv⟩).val))
   {w cap:ℕ}
   (_v9:(w:R)/S3*((O'_class4 (m*n) h6 A).card:R)<=(d.card:R))
   (_hcap:(cap:R)/S3*((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R)<=(F.card:R))
   (p:kj) (_hp:p=kk j K w_num B rq baseCov A D)
   (hc:ka),
  let eY_use:=if q=true then p.eY7 else p.eY
   let ewX_use:=if q=true then p.ewXLeft else p.ewXPlain
   ((kl w p.rO p.rU p.eX eY_use ewX_use p.ewY p.baseCov cap hc:R)/S3) *
       ((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R) <=
     ((nbrSet i.σ d ∩ F).card:R)) :=
  ⟨fun {j K N_hi w_num B rq m n W} hm hmn hN h9 hNhi Y hsq hr_tail hrq i h6 hO_sub hO_card v5 A D hcomp baseCov hbaseCov h12 {d} h16 {F} v6 q v4 hnbr_X hnbr_Y h7_safe {w cap} v9 hcap p hp hc => by
 have hp_rO:p.rO=kd j w_num A:=hp ▸ rfl;have v2:p.rU=kf j K w_num D:=hp ▸ rfl;have hp_eX:p.eX=(kk j K w_num B rq baseCov A D).eX:=hp ▸ rfl;have hp_eY:p.eY=(kk j K w_num B rq baseCov A D).eY:=hp ▸ rfl;have hp_eY7:p.eY7=(kk j K w_num B rq baseCov A D).eY7:=hp ▸ rfl;have v7:p.ewXPlain=kh j K true D (kf j K w_num D):=hp ▸ rfl;have hp_ewXLeft:p.ewXLeft=(kk j K w_num B rq baseCov A D).ewXLeft:=hp ▸ rfl;have hp_ewY:p.ewY=kh j K false A (kd j w_num A):=hp ▸ rfl;have hp_baseCov:p.baseCov=baseCov:=hp ▸ rfl;clear hp;set N:=m*n;set eY_use:=if q=true then p.eY7 else p.eY;set ewX_use:=if q=true then p.ewXLeft else p.ewXPlain
 set h5:=((O'_class4 N h6 A).card:R);set U_c:=((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R);let wV:Fin m × Fin n->R:=fun v=>if hv:v ∈ V_set m n then W_Q (i.σ ⟨v,hv⟩).val else 0
 have hwV_nn:∀ v,0<=wV v:=fun v=>by by_cases hv:v ∈ V_set m n <;> simp [wV,hv,Z0a]
 have v1:(0:R) < S3:=ko;have hmS:(0:R) < mScale:=by norm_num [mScale]
 have h14:0<=h5:=cast_nonneg _;have Z:0<=U_c:=cast_nonneg _;have h11:O'_class4 N h6 A ⊆ parityClass4 N true A:=by
   dsimp [O'_class4];split_ifs <;> [exact sdiff_subset;exact fun _ h=>h]
 have hE'_sub:E'_class4 N i.E_safe D ⊆ parityClass4 N false D:=by
   dsimp [E'_class4];split_ifs <;> [exact sdiff_subset;exact fun _ h=>h]
 have hmem_E':∀ {x M},x ∈ E'_class4 N i.E_safe M->maskOf4 x=M:=fun {x M} hx=>by
   dsimp [E'_class4] at hx;split_ifs at hx
   . have hp:=(mem_filter.mp (mem_sdiff.mp hx).1).2;simp only [Bool.and_eq_true,beq_iff_eq] at hp;exact hp.2
   . have hp:=(mem_filter.mp hx).2;simp only [Bool.and_eq_true,beq_iff_eq] at hp;exact hp.2
 have hrO:(c4 A:R)/30*(N:R)<=(p.rO:R)/S3*h5 :=
   hp_rO ▸ kw hN h9 Y hO_sub (hO_card.trans v5) A h12.1
 have hrU:(c4 D:R)/30*(N:R)<=(p.rU:R)/S3*U_c :=
   v2 ▸ kz hm hmn hN h9 Y hsq i v5 D h12.2.1
 have h15:0 < h5:=Z0c (by omega:0 < N) h14 hrO;have h10:∀ {y₀:ℕ},y₀ ∈ d->∀ {r_t:ℕ},W_Q y₀<=(r_t:R)/S3 ->
     ((nbrSet i.σ d ∩ F).card:R) >=
       ((cap:R) - ((eY_use:R)+((cdiv (4*p.rU*r_t) S3:ℕ):R)))/S3*U_c:=fun {y₀} hy₀ {r_t} hy₀_WQ=>by
   set Q:=if q=true then
     U_slice m n (stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D) (stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D+m) else ∅
   set S:=F \ Q;have hy₀P:=mem_filter.mp (h11 (h16 hy₀));have hy₀I:=mem_Icc.mp hy₀P.1;have hy₀_par:y₀ % 2=1/\maskOf4 y₀=A:=by
     have h:=hy₀P.2;simp only [Bool.and_eq_true,beq_iff_eq] at h;exact h
   let E:=(Z07 m n i.c₁ i.c₂ i.c₃ i.c₄ D).filter
     (fun v=>∃ hv:v ∈ V_set m n,(∃ u ∈ S,gridAdj m n u v)/\¬ Nat.Coprime (i.σ ⟨v,hv⟩).val y₀)
   let H:=(Z09 m n i.c₁ i.c₂ D).filter
     (fun v=>∃ hv:v ∈ V_set m n,¬ Nat.Coprime (i.σ ⟨v,hv⟩).val y₀)
   let U:=S \ (nbrSet i.σ d ∩ S);have hbadU_sub:U ⊆ (E ∪ H).biUnion (y6 m n):=fun u hu=>by
     rcases mem_sdiff.mp hu with ⟨huK,huN⟩;have hex:∃ v,∃ hv:v ∈ V_set m n,gridAdj m n u v/\¬ Nat.Coprime y₀ (i.σ ⟨v,hv⟩).val:=by
       by_contra hall;push Not at hall;exact huN (mem_inter.mpr ⟨mem_filter.mpr ⟨Z0p D (v6 (mem_sdiff.mp huK).1),y₀,hy₀,hall⟩,huK⟩)
     obtain ⟨v,G,h13,hnc⟩:=hex;refine mem_biUnion.mpr ⟨v,?_,mem_gridNbr3.mpr (gridAdj_symm h13)⟩;rcases hnbr_Y u huK v G h13 with hvs | hvb
     . exact Finset.mem_union_left _ (mem_filter.mpr ⟨hvs,G,⟨u,huK,h13⟩,fun h=>hnc h.symm⟩)
     . exact Finset.mem_union_right _ (mem_filter.mpr ⟨hvb,G,fun h=>hnc h.symm⟩)
   let vToE:Fin m × Fin n->ℕ:=fun v=>if hv:v ∈ V_set m n then (i.σ ⟨v,hv⟩).val else 0
   have hinj_st:Set.InjOn vToE E:=fun v₁ hv1 v₂ hv2 heq=>by
     have h1:=(mem_filter.mp (mem_filter.mp hv1).1).1;have h2:=(mem_filter.mp (mem_filter.mp hv2).1).1;dsimp [vToE] at heq;rw [dif_pos h1,dif_pos h2] at heq;exact congrArg Subtype.val (i.σ.injective (Subtype.ext heq))
   let S_E:Finset ℕ:=if (∀ y ∈ d,¬ 7 ∣ y) then E'_class4 N i.E_safe D
     else (E'_class4 N i.E_safe D).filter (fun e=>¬ 7 ∣ e)
   have hSE_sub:S_E ⊆ parityClass4 N false D:=by
     dsimp [S_E];split_ifs <;> [exact hE'_sub;exact (filter_subset _ _).trans hE'_sub]
   have h7_SE:¬ 7 ∣ y₀\/∀ e ∈ S_E,¬ 7 ∣ e:=by
     dsimp [S_E];split_ifs with h7T <;> [exact .inl (h7T y₀ hy₀);exact .inr fun _ he=>(mem_filter.mp he).2]
   have himg_st:E.image vToE ⊆ S_E.filter (fun e=>¬ Nat.Coprime e y₀):=fun e he=>by
     rcases mem_image.mp he with ⟨v,hv,rfl⟩;rcases mem_filter.mp hv with ⟨hvs,G,⟨u,huK,h13⟩,hnc⟩;dsimp [vToE];rw [dif_pos G];have v3:=(mem_filter.mp hvs).2;dsimp [Z07,stripVStart,stripVEnd] at v3;have he_E':(i.σ ⟨v,G⟩).val ∈ E'_class4 N i.E_safe D :=
       if hlt:colIdx v < stripCut7 i.d01 i.d00 i.d10 i.d11 D then
         (mem_filter.mp (i.hV_7 D v G v3.1 hlt)).1
       else (mem_filter.mp (i.hV_not7 D v G (le_of_not_lt hlt) v3.2)).1
     refine mem_filter.mpr ⟨?_,hnc⟩;dsimp [S_E];split_ifs with h7T
     . exact he_E'
     . exact mem_filter.mpr ⟨he_E',(h7_safe.resolve_left h7T) u (mem_sdiff.mp huK).1 v G h13⟩
   have hbad_st_r:(E.card:R)<=((p.rU:R)/S3*W_Q y₀+Z0i j B rq p.rU)*U_c:=by
     have hst_c:(E.card:R)<=((S_E.filter (fun e=>¬ Nat.Coprime e y₀)).card:R):=by
       exact_mod_cast (card_image_of_injOn hinj_st ▸ card_le_card himg_st)
     exact hst_c.trans (Z0l Y h9 hNhi hr_tail hrq hSE_sub (isOdd:=false) (M_other:=A)
       (by rcases A with ⟨⟨⟩,⟨⟩⟩ <;> rcases D with ⟨⟨⟩,⟨⟩⟩ <;> revert hcomp <;> decide)
       hy₀I.1 hy₀I.2 (by simp [hy₀_par.1]) hy₀_par.2 h7_SE Z hrU)
   have h7:H.card<=if D=(false,true)\/D=(false,false) then 1 else 0:=by
     by_cases hDbd:D=(false,true)\/D=(false,false)
     . rw [if_pos hDbd,card_le_one];intro v₁ hv1 v₂ hv2;rcases mem_filter.mp hv1 with ⟨hb1,hv1V,hnc1⟩;rcases mem_filter.mp hv2 with ⟨hb2,hv2V,hnc2⟩;have hcop2y:Nat.Coprime y₀ 2:=Nat.Coprime.symm ((by decide:Nat.Prime 2).coprime_iff_not_dvd.mpr (by omega));have hbd_dvd:∀ v (G:v ∈ V_set m n),v ∈ Z09 m n i.c₁ i.c₂ D->¬ Nat.Coprime (i.σ ⟨v,G⟩).val y₀ ->
           ∃ p,(p.Prime/\N < 32*p)/\(i.σ ⟨v,G⟩).val=2*p/\p ∣ y₀:=fun v G hb hnc=>by
         have he_bd:(i.σ ⟨v,G⟩).val ∈ E_wild4_hi N:=i.hV_border v G (by
           rcases hDbd with rfl | rfl <;> dsimp [Z09] at hb <;> [exact .inl (mem_filter.mp hb).2;exact .inr (mem_filter.mp hb).2])
         rcases mem_image.mp he_bd with ⟨p,hpf,he⟩;have hpw:=mem_filter.mp hpf;have hnc2:¬ Nat.Coprime y₀ (2*p):=by rw [he];exact fun h=>hnc h.symm
         rw [coprime_mul_iff_right] at hnc2;exact ⟨p,hpw.2,he.symm,hpw.2.1.dvd_iff_not_coprime.mpr fun h=>hnc2 ⟨hcop2y,h.symm⟩⟩
       obtain ⟨p₁,hp1w,he1,hd1⟩:=hbd_dvd v₁ hv1V hb1 hnc1;obtain ⟨p₂,hp2w,he2,hd2⟩:=hbd_dvd v₂ hv2V hb2 hnc2;exact congrArg Subtype.val (i.σ.injective (Subtype.ext (he1.trans ((congrArg (2*·) (one_prime_gt_div32 (by omega) hy₀I.1 hy₀I.2 hp1w hp2w hd1 hd2)).trans he2.symm))))
     . rw [if_neg hDbd];have h0:H=∅:=by dsimp [H];rw [Z0u hDbd];simp
       simp [h0]
   have hbadU_card:(U.card:R)<=4*(E.card:R)+4*(H.card:R):=by
     have h3:∑ v ∈ E ∪ H,(y6 m n v).card<=4*(E.card+H.card) :=
       (sum_le_sum fun v _=>card_gridNeighbors_le m n v).trans
         (by rw [sum_const,smul_eq_mul,mul_comm];exact Nat.mul_le_mul_left 4 (card_union_le _ _))
     exact_mod_cast (card_le_card hbadU_sub).trans (card_biUnion_le.trans (h3.trans_eq (by ring)))
   have h4bd_r:4*(H.card:R) <=
       ((if D=(false,true)\/D=(false,false) then 4*cdiv (30*p.rU) (c4 D*j) else 0:ℕ):R)/S3*U_c:=by
     by_cases hDbd:D=(false,true)\/D=(false,false)
     . rw [if_pos hDbd] at h7 ⊢
       calc 4*(H.card:R)<=4*1:=by linarith [(by exact_mod_cast h7:(H.card:R)<=1)]
         _<=4*(((cdiv (30*p.rU) (c4 D*j):ℕ):R)/S3*U_c):=y3 (k3 D Y h9 Z hrU) (by norm_num)
         _=_:=by rw [cast_mul];push_cast;ring
     . rw [if_neg hDbd] at h7 ⊢;rw [le_zero.mp h7];simp
   have hdrop_r:(Q.card:R) <=
       ((if q=true then cdiv (cdiv (cdiv (15*S3) K+cdiv (60*S3) j) (c4 D)*p.rU) S3 else 0:ℕ):R)/S3*U_c:=by
     by_cases hvl:q=true
     . rw [if_pos hvl];dsimp [Q];rw [if_pos hvl];have hm0:0 < m:=by omega
       have hb:=Z01 i D;have h:=card_U_slice_le_half_add hm0 (Nat.le_add_right _ _) (by omega:stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D+m<=N);rw [Nat.add_sub_cancel_left] at h;have hm2:((m/2:ℕ):R)<=(m:R)/2:=by rw [le_div_iff₀ (by norm_num)];exact_mod_cast div_mul_le_self m 2
       exact Z05 hmn h9 Y hsq i D hrU _ (by
         have h1:((U_slice m n (stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D)
             (stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D+m)).card:R)<=((m/2:ℕ):R)+1:=by exact_mod_cast h
         linarith)
     . rw [if_neg hvl];dsimp [Q];rw [if_neg hvl];simp
   have h4rt:4*((p.rU:R)/S3*W_Q y₀*U_c)<=((cdiv (4*p.rU*r_t) S3:ℕ):R)/S3*U_c:=by
     have h1:4*((p.rU:R)/S3*W_Q y₀*U_c)<=(((4*p.rU*r_t:ℕ):R)/S3)/S3*U_c:=by
       have hfac:(0:R)<=4*((p.rU:R)/S3):=mul_nonneg (by norm_num) (div_nonneg (cast_nonneg _) v1.le)
       calc _=(4*((p.rU:R)/S3)*W_Q y₀)*U_c:=by ring
         _<=(4*((p.rU:R)/S3)*((r_t:R)/S3))*U_c:=y2 (y3 hy₀_WQ hfac) Z
         _=_:=by rw [cast_mul,cast_mul];ring
     exact h1.trans (y2 (y0 (cdiv_ge (by exact_mod_cast ko)) v1.le) Z)
   have hUkeep_lb:(F.card:R) - (Q.card:R)<=(S.card:R):=by
     have h1:F.card - Q.card<=S.card:=by
       have hc:=(card_le_card (show F ⊆ S ∪ Q from
         fun x hx=>by by_cases hd:x ∈ Q <;> simp [S,hx,hd])).trans (card_union_le _ _);omega
     by_cases h:Q.card<=F.card
     . rw [← cast_sub h];exact_mod_cast h1
     . linarith [show (F.card:R) < Q.card by exact_mod_cast Nat.lt_of_not_ge h,(cast_nonneg S.card:(0:R)<=_)]
   have hnbr_r:(S.card:R) - (U.card:R)<=((nbrSet i.σ d ∩ F).card:R) :=
     (Z0s S (nbrSet i.σ d)).trans (by exact_mod_cast card_le_card (inter_subset_inter_left sdiff_subset))
   have heY_eq:((eY_use:R)/S3*U_c)=4*Z0i j B rq p.rU*U_c +
       ((if D=(false,true)\/D=(false,false) then 4*cdiv (30*p.rU) (c4 D*j) else 0:ℕ):R)/S3*U_c +
       ((if q=true then cdiv (cdiv (cdiv (15*S3) K+cdiv (60*S3) j) (c4 D)*p.rU) S3 else 0:ℕ):R)/S3*U_c:=by
     dsimp only [eY_use];by_cases hvl:q=true
     . rw [if_pos hvl,if_pos hvl,hp_eY7];dsimp only [kk];rw [← v2];have hDor:D=(true,false)\/D=(true,true):=by have:=v4 hvl;rcases D with ⟨⟨⟩,⟨⟩⟩ <;> simp at this ⊢
       have hnbd:¬ (D=(false,true)\/D=(false,false)):=by rcases hDor with rfl | rfl <;> decide
       rw [if_pos hDor,if_neg hnbd,Nat.add_zero,cast_add,add_div,Z0j,add_mul];simp only [cast_zero,zero_div,zero_mul,add_zero]
     . rw [if_neg hvl,if_neg hvl,hp_eY];dsimp only [kk];rw [← v2];rw [cast_add,add_div,Z0j,add_mul];simp only [cast_zero,zero_div,zero_mul,add_zero]
   rw [ge_iff_le,show ((cap:R) - ((eY_use:R)+((cdiv (4*p.rU*r_t) S3:ℕ):R)))/S3*U_c =
       (cap:R)/S3*U_c - (eY_use:R)/S3*U_c - ((cdiv (4*p.rU*r_t) S3:ℕ):R)/S3*U_c by ring,heY_eq]
   linarith [show 4*((p.rU:R)/S3*W_Q y₀+Z0i j B rq p.rU)*U_c =
     4*((p.rU:R)/S3*W_Q y₀*U_c)+4*Z0i j B rq p.rU*U_c by ring]
 cases hc with
 | n=>simp [kl]
 | x ki =>
   dsimp only [kl];cases hki:ksList[ki]? with
   | none=>simp
   | some k =>
   cases hew:ewX_use[ki]? with
   | none=>simp
   | some ewX_k =>
   dsimp only;by_cases ha:w > p.eX;swap
   . rw [if_neg ha];simp
   rw [if_pos ha];set T:=((w - p.eX)*S3)/p.rO;by_cases htau:T > 0;swap
   . rw [if_neg htau];simp
   rw [if_pos htau];set val:=cdiv ((4 ^ k)*ewX_k*(S3 ^ k)) (1000*(T ^ k));by_cases hcap_v:val<=cap;swap
   . exact Z0t Z hcap_v (cast_nonneg _)
   rw [cast_sub hcap_v];let L:=Z07 m n i.c₁ i.c₂ i.c₃ i.c₄ D ∪
     (if q=true then Z08 m n i.c₃ i.c₄ D else ∅)
   let U:=F \ (nbrSet i.σ d ∩ F);have hk_ge2:2<=k:=(kq?_mem hki).2;have hk_ge1:1<=k:=by omega
   let gV:Fin m × Fin n->R:=fun v =>
     if hv:v ∈ V_set m n then ((d.filter (fun y=>¬ Nat.Coprime y (i.σ ⟨v,hv⟩).val)).card:R) else 0
   have hgV_nn:∀ v,0<=gV v:=fun v=>by by_cases hv:v ∈ V_set m n <;> simp [gV,hv]
   have hper_u:∀ u ∈ U,((T:R)/S3) ^ k <=
       (4:R) ^ (k - 1)*∑ v ∈ (y6 m n u).filter (fun v=>v ∈ L),(wV v) ^ k:=by
     intro u hu;have huU:=(mem_sdiff.mp hu).1;have huSet:u ∈ U_set m n:=Z0p D (v6 huU);have huNot:=(mem_sdiff.mp hu).2;have hcov:d ⊆ ((y6 m n u).filter (fun v=>v ∈ V_set m n)).biUnion
         (fun v=>if hv:v ∈ V_set m n then d.filter (fun y=>¬ Nat.Coprime y (i.σ ⟨v,hv⟩).val) else ∅):=by
       intro y hyT;have hex:∃ v,∃ hv:v ∈ V_set m n,gridAdj m n u v/\¬ Nat.Coprime y (i.σ ⟨v,hv⟩).val:=by
         by_contra hall;push Not at hall;exact huNot (mem_inter.mpr ⟨mem_filter.mpr ⟨huSet,y,hyT,hall⟩,huU⟩)
       obtain ⟨v,G,h13,hnc⟩:=hex;refine mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_gridNbr3.mpr h13,G⟩,?_⟩;rw [dif_pos G];exact mem_filter.mpr ⟨hyT,hnc⟩
     have hT_le1:(d.card:R)<=∑ v ∈ (y6 m n u).filter (fun v=>v ∈ V_set m n),gV v:=by
       have h1_nat:d.card <=
           ∑ v ∈ (y6 m n u).filter (fun v=>v ∈ V_set m n),
             (if hv:v ∈ V_set m n then (d.filter (fun y=>¬ Nat.Coprime y (i.σ ⟨v,hv⟩).val)).card else 0):=by
         refine (card_le_card hcov).trans (card_biUnion_le.trans (sum_le_sum fun v _=>?_))
         split_ifs <;> simp
       calc (d.card:R) <=
           ((∑ v ∈ (y6 m n u).filter (fun v=>v ∈ V_set m n),
             (if hv:v ∈ V_set m n then (d.filter (fun y=>¬ Nat.Coprime y (i.σ ⟨v,hv⟩).val)).card else 0):ℕ):R):=by
             exact_mod_cast h1_nat
         _=_:=by
             rw [cast_sum];refine sum_congr rfl fun v _=>?_
             dsimp [gV];split_ifs <;> simp
     let J:=(y6 m n u).filter (fun v=>v ∈ L)
     let h8:=(y6 m n u).filter (fun v=>v ∈ Z09 m n i.c₁ i.c₂ D)
     have hsplitV:(y6 m n u).filter (fun v=>v ∈ V_set m n) ⊆ J ∪ h8:=by
       intro v hv;rcases mem_filter.mp hv with ⟨hgn,G⟩;rcases hnbr_X u huU v G (mem_gridNbr3.mp hgn) with h1 | h2 | ⟨hvl,h3⟩
       . exact Finset.mem_union_left _ (mem_filter.mpr ⟨hgn,Finset.mem_union_left _ h1⟩)
       . exact Finset.mem_union_right _ (mem_filter.mpr ⟨hgn,h2⟩)
       . exact Finset.mem_union_left _ (mem_filter.mpr ⟨hgn,Finset.mem_union_right _ (by rw [if_pos hvl];exact h3)⟩)
     have hsum_rel:∑ v ∈ J,gV v <=
         ∑ v ∈ J,((p.rO:R)/S3*wV v+Z0i j B rq p.rO)*h5:=by
       refine sum_le_sum fun v hv=>?_
       rcases mem_filter.mp hv with ⟨hgn,hvR⟩;have h13:=mem_gridNbr3.mp hgn;by_cases G:v ∈ V_set m n
       . dsimp [gV,wV];rw [dif_pos G,dif_pos G];have hvI:=mem_evenLabels.mp (i.σ ⟨v,G⟩).2;have h7_v:¬ 7 ∣ (i.σ ⟨v,G⟩).val\/∀ y ∈ d,¬ 7 ∣ y :=
           h7_safe.imp_left (fun h=>Or.inr h) |>.elim id (fun h=>.inl (h u huU v G h13))
         have hmask_v:∃ M_v:y4,maskOf4 (i.σ ⟨v,G⟩).val=M_v/\compatible4 A M_v=true:=by
           rcases mem_union.mp hvR with hvS | hvL
           . refine ⟨D,?_,hcomp⟩;have v3:=(mem_filter.mp hvS).2;dsimp [Z07,stripVStart,stripVEnd] at v3;have hm_E:(i.σ ⟨v,G⟩).val ∈ E'_class4 N i.E_safe D :=
               if hlt:colIdx v < stripCut7 i.d01 i.d00 i.d10 i.d11 D then
                 (mem_filter.mp (i.hV_7 D v G v3.1 hlt)).1
               else (mem_filter.mp (i.hV_not7 D v G (le_of_not_lt hlt) v3.2)).1
             exact hmem_E' hm_E
           . by_cases hvl:q=true
             . rw [if_pos hvl] at hvL;have hD1:=v4 hvl;refine ⟨if D=(true,false) then (false,false) else (true,false),?_,Z0n hcomp hD1⟩;rcases D with ⟨⟨⟩,⟨⟩⟩ <;> simp at hD1 <;> dsimp [Z08] at hvL
               . obtain ⟨_,hR00_sub,_,_,hR00_map⟩:=i.hR00;have hr:=(mem_filter.mp hvL).2;exact hmem_E' (mem_filter.mp (hR00_sub (hR00_map v G hr.1 hr.2))).1
               . obtain ⟨_,hR10_sub,_,_,hR10_map⟩:=i.hR10;have hr:=(mem_filter.mp hvL).2;exact hmem_E' (mem_filter.mp (hR10_sub (hR10_map v G hr.1 hr.2))).1
             . rw [if_neg hvl] at hvL;simp at hvL
         obtain ⟨M_v,hMv_eq,hMv_c⟩:=hmask_v;have hcompat_b:!(A.1 && M_v.1) && !(A.2 && M_v.2)=true:=by
           rcases A with ⟨⟨⟩,⟨⟩⟩ <;> rcases M_v with ⟨⟨⟩,⟨⟩⟩ <;> revert hMv_c <;> decide
         exact Z0l Y h9 hNhi hr_tail hrq (h16.trans h11) hcompat_b
           hvI.1 hvI.2.1 (by simp [hvI.2.2]) hMv_eq h7_v h14 hrO
       . dsimp [gV,wV];rw [dif_neg G,dif_neg G,mul_zero,zero_add];exact mul_nonneg (Z0k j B rq p.rO) h14
     have hsum_bd:∑ v ∈ h8,gV v <=
         ((if D=(false,true)\/D=(false,false) then 2*(cdiv (32*p.rO) j+cdiv (30*p.rO) j) else 0:ℕ):R)/S3*h5:=by
       by_cases hDbd:D=(false,true)\/D=(false,false)
       . rw [if_pos hDbd];let c_bd:=((cdiv (32*p.rO) j+cdiv (30*p.rO) j:ℕ):R)/S3*h5;have hper:∀ v ∈ h8,gV v<=c_bd:=fun v hv=>by
           obtain ⟨G,hbd_le⟩:=Z0m hN h9 Y i A D hDbd hrO (mem_filter.mp hv).2;dsimp [gV];rw [dif_pos G];exact hbd_le d h16
         have hNbd_c:(h8.card:R)<=2:=by exact_mod_cast (Z0q i D).2.2 u (v6 huU)
         calc ∑ v ∈ h8,gV v<=∑ _v ∈ h8,c_bd:=sum_le_sum hper
           _=(h8.card:R)*c_bd:=by rw [sum_const,nsmul_eq_mul]
           _<=2*c_bd:=y2 hNbd_c (mul_nonneg (div_nonneg (cast_nonneg _) v1.le) h14)
           _=_:=by dsimp [c_bd];rw [cast_mul];push_cast;ring
       . rw [if_neg hDbd,show h8=∅ by dsimp [h8];rw [Z0u hDbd];simp];simp
     have hNrel_c:J.card<=4 :=
       (card_le_card (filter_subset _ _)).trans (card_gridNeighbors_le m n u)
     have hconst_r:∑ _v ∈ J,Z0i j B rq p.rO*h5<=4*Z0i j B rq p.rO*h5:=by
       rw [sum_const,nsmul_eq_mul];have hNc:(J.card:R)<=4:=by exact_mod_cast hNrel_c
       exact (y2 hNc (mul_nonneg (Z0k _ _ _ _) h14)).trans_eq (by ring)
     have hsum_all_u:(d.card:R) <=
         ((p.rO:R)/S3*∑ v ∈ J,wV v)*h5+(p.eX:R)/S3*h5:=by
       have hsplit_sum:∑ v ∈ (y6 m n u).filter (fun v=>v ∈ V_set m n),gV v<=∑ v ∈ J,gV v+∑ v ∈ h8,gV v:=by
         have hsub_s:=sum_le_sum_of_subset_of_nonneg hsplitV (fun v _ _=>hgV_nn v)
         have hui:=sum_union_inter (s₁:=J) (s₂:=h8) (f:=gV);have hi_nn:0<=∑ v ∈ J ∩ h8,gV v:=sum_nonneg fun v _=>hgV_nn v
         linarith
       have hrel_alg:∑ v ∈ J,((p.rO:R)/S3*wV v+Z0i j B rq p.rO)*h5 =
           ((p.rO:R)/S3*∑ v ∈ J,wV v)*h5+∑ _v ∈ J,Z0i j B rq p.rO*h5:=by
         rw [mul_sum,sum_mul,← sum_add_distrib];exact sum_congr rfl fun _ _=>by ring
       have heX_eq:(p.eX:R)/S3*h5=4*Z0i j B rq p.rO*h5 +
           ((if D=(false,true)\/D=(false,false) then 2*(cdiv (32*p.rO) j+cdiv (30*p.rO) j) else 0:ℕ):R)/S3*h5:=by
         rw [hp_eX];dsimp only [kk];rw [← hp_rO,cast_add,add_div,Z0j,add_mul]
       linarith
     have hrO_pos:(0:R) < p.rO:=Z0d (by omega:0 < N) hrO;have htau_le:((T:R)/S3)<=∑ v ∈ J,wV v:=by
       have h1:(w:R)/S3<=(p.rO:R)/S3*∑ v ∈ J,wV v+(p.eX:R)/S3 :=
         le_of_mul_le_mul_right (by linarith [v9.trans hsum_all_u]) h15
       have h2:(T:R)*(p.rO:R)<=((w:R) - (p.eX:R))*S3:=by
         rw [← cast_sub ha.le];exact_mod_cast div_mul_le_self ((w - p.eX)*S3) p.rO
       have h3:(T:R)/S3*((p.rO:R)/S3)<=(w:R)/S3 - (p.eX:R)/S3:=by
         calc _=((T:R)*(p.rO:R))/(S3*S3):=by ring
           _<=(((w:R) - (p.eX:R))*S3)/(S3*S3):=y0 h2 (by positivity)
           _=(w:R)/S3 - (p.eX:R)/S3:=by field_simp [v1.ne']
       exact le_of_mul_le_mul_left (by linarith:((p.rO:R)/S3)*((T:R)/S3)<=_) (div_pos hrO_pos v1)
     exact (pow_le_pow_left₀ (by positivity) htau_le k).trans (four_nbr_pow_mean hNrel_c (fun v _=>hwV_nn v) hk_ge1)
   have hbad_pow:(U.card:R)*((T:R)/S3) ^ k<=(4:R) ^ k*∑ v ∈ L,(wV v) ^ k:=by
     have hsum_u:(U.card:R)*((T:R)/S3) ^ k <=
         (4:R) ^ (k - 1)*∑ u ∈ U,∑ v ∈ (y6 m n u).filter (fun v=>v ∈ L),(wV v) ^ k:=by
       rw [mul_sum,← nsmul_eq_mul,← sum_const];exact sum_le_sum hper_u
     have hswap:∑ u ∈ U,∑ v ∈ (y6 m n u).filter (fun v=>v ∈ L),(wV v) ^ k <=
         ∑ v ∈ L,4*(wV v) ^ k:=by
       have h1:∀ u ∈ U,∑ v ∈ (y6 m n u).filter (fun v=>v ∈ L),(wV v) ^ k =
           ∑ v ∈ L,(if v ∈ y6 m n u then (wV v) ^ k else 0):=fun u _=>by
         rw [← sum_filter];exact sum_congr (by ext v;simp only [mem_filter];tauto) (fun _ _=>rfl)
       rw [sum_congr rfl h1,sum_comm];refine sum_le_sum fun v _=>?_
       rw [← sum_filter,sum_const,nsmul_eq_mul];have hcn:((U.filter (fun u=>v ∈ y6 m n u)).card:R)<=4:=by
         exact_mod_cast (card_le_card fun u hu=>mem_gridNbr3.mpr (gridAdj_symm (mem_gridNbr3.mp (mem_filter.mp hu).2))).trans (card_gridNeighbors_le m n v)
       exact y2 hcn (pow_nonneg (hwV_nn v) k)
     calc _<=(4:R) ^ (k - 1)*_:=hsum_u.trans (y3 hswap (pow_nonneg (by norm_num) _))
       _=_:=by rw [← mul_sum,← mul_assoc,← pow_succ 4 (k - 1),Nat.sub_add_cancel hk_ge1]
   have hVrel_mom:∑ v ∈ L,(wV v) ^ k<=(ewX_k:R)/mScale*U_c:=by
     change ∑ v ∈ L,(if hv:v ∈ V_set m n then W_Q (i.σ ⟨v,hv⟩).val else 0) ^ k<=_;by_cases hvl:q=true
     . have hew':p.ewXLeft[ki]?=some ewX_k:=by dsimp only [ewX_use] at hew;rwa [if_pos hvl] at hew
       have hD1:=v4 hvl;have hDL:D=(true,false)\/D=(true,true):=by rcases D with ⟨⟨⟩,⟨⟩⟩ <;> simp at hD1 ⊢
       rw [hp_ewXLeft] at hew';dsimp only [kk] at hew';rw [if_pos hDL,← v2] at hew';rw [show L=Z07 m n i.c₁ i.c₂ i.c₃ i.c₄ D ∪ Z08 m n i.c₃ i.c₄ D by dsimp only [L];rw [if_pos hvl]];exact Z0e hm hmn hN h9 Y hsq i v5 D hDL hrU (h12.2.2 hD1).1 (h12.2.2 hD1).2 hki hew'
     . have hew':p.ewXPlain[ki]?=some ewX_k:=by dsimp only [ewX_use] at hew;rwa [if_neg hvl] at hew
       rw [v7,← v2] at hew';rw [show L=Z07 m n i.c₁ i.c₂ i.c₃ i.c₄ D by dsimp only [L];rw [if_neg hvl,Finset.union_empty]];exact Z0b hsq Y h9 hN rfl i D hrU hki hew'
   have hbad_ub:(U.card:R)<=(val:R)/S3*U_c:=by
     have htau_pos:(0:R) < ((T:R)/S3) ^ k:=pow_pos (div_pos (by exact_mod_cast htau) v1) k;have htau_ne:(T:R)≠0:=cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp htau);have v8:(mScale:R)=1000*S3:=by exact_mod_cast kp
     have hcd:=cdiv_ge (a:=(4 ^ k)*ewX_k*(S3 ^ k)) (b:=1000*T ^ k) (Nat.mul_pos (by decide) (pow_pos htau));have h1:(U.card:R)<=((((4 ^ k*ewX_k*S3 ^ k:ℕ):R)/((1000*T ^ k:ℕ):R))/S3)*U_c:=by
       calc (U.card:R)<=((4:R) ^ k*((ewX_k:R)/(1000*S3)*U_c))/(((T:R)/S3) ^ k) :=
           (le_div_iff₀ htau_pos).mpr (by rw [← v8];exact hbad_pow.trans (y3 hVrel_mom (by positivity)))
         _=_:=by rw [cast_mul,cast_mul,cast_mul,cast_pow,cast_pow,cast_pow,div_pow];push_cast;field_simp [v1.ne',htau_ne]
     exact h1.trans (y2 (y0 hcd v1.le) Z)
   have hnbr_r:(F.card:R) - (U.card:R)<=((nbrSet i.σ d ∩ F).card:R) :=
     Z0s F (nbrSet i.σ d)
   rw [sub_div,sub_mul];linarith
 | y ki rt =>
   dsimp only [kl];cases hki:ksList[ki]? with
   | none=>simp
   | some k =>
   cases hew:p.ewY[ki]? with
   | none=>simp
   | some ewY_k =>
   dsimp only;by_cases hycond:0 < w/\ewY_k*(S3 ^ k)<=1000*w*(rt ^ k);swap
   . rw [if_neg hycond];simp
   rw [if_pos hycond];set val:=eY_use+cdiv (4*p.rU*rt) S3;by_cases hcap_v:val<=cap;swap
   . exact Z0t Z hcap_v (cast_nonneg _)
   rw [cast_sub hcap_v];have hT_pos:(0:R) < d.card :=
     lt_of_lt_of_le (mul_pos (div_pos (by exact_mod_cast hycond.1) v1) h15) v9
   obtain ⟨y₀,hy₀,hy₀_min⟩:=d.exists_min_image (fun y=>(W_Q y) ^ k)
     (card_pos.mp (by exact_mod_cast hT_pos))
   have hewY_eq:ewY_k=ewMaskNat dpTblLit j K false A p.rO k:=by
     rw [hp_ewY,← hp_rO] at hew;dsimp only [kh] at hew;rw [getElem?_map,hki] at hew;cases hew;rfl
   have hmomY:=hewY_eq ▸ ewMaskNat_sound hsq Y h9 hN (h16.trans h11) (kq?_mem hki).1 hrO;have hy₀_sum:((w:R)/S3*h5)*(W_Q y₀) ^ k<=(ewY_k:R)/mScale*h5:=calc
     _<=(d.card:R)*(W_Q y₀) ^ k:=y2 v9 (pow_nonneg (Z0a y₀) k)
     _<=∑ y ∈ d,(W_Q y) ^ k:=by rw [← nsmul_eq_mul,← sum_const];exact sum_le_sum hy₀_min
     _<=_:=hmomY
   have ha_r:(0:R) < w:=(by exact_mod_cast hycond.1);have v8:(mScale:R)=1000*S3:=by exact_mod_cast kp
   have hy₀_pow:(W_Q y₀) ^ k<=((rt:R)/S3) ^ k:=by
     have h2:(w:R)/S3*(W_Q y₀) ^ k<=(ewY_k:R)/mScale :=
       le_of_mul_le_mul_right (by linarith:((w:R)/S3*(W_Q y₀) ^ k)*h5<=((ewY_k:R)/mScale)*h5) h15
     have h3:(ewY_k:R)*(S3:R) ^ k<=1000*(w:R)*(rt:R) ^ k:=(by exact_mod_cast hycond.2);have h4:(ewY_k:R)/mScale/((w:R)/S3)<=((rt:R)/S3) ^ k:=by
       rw [v8,div_pow,show (ewY_k:R)/(1000*S3)/((w:R)/S3) =
           ((ewY_k:R)*(S3:R) ^ k)/(1000*(w:R)*(S3:R) ^ k) by field_simp [v1.ne',ha_r.ne']]
       exact (y0 h3 (by positivity)).trans_eq (by field_simp [ha_r.ne',v1.ne'])
     exact ((le_div_iff₀ (div_pos ha_r v1)).mpr (by linarith)).trans h4
   have hres:=h10 hy₀ ((pow_le_pow_iff_left₀ (Z0a y₀) (by positivity)
     (by have:=(kq?_mem hki).2;omega)).mp hy₀_pow)
   dsimp only [val];rw [cast_add];exact hres
 | c idx =>
   dsimp only [kl];cases hbc:p.baseCov[idx]? with
   | none=>simp
   | some td =>
   rcases td with ⟨tc,d_cov⟩;dsimp only;by_cases hcov:cdiv (p.rO*d_cov) S3 < w;swap
   . rw [if_neg hcov];simp
   rw [if_pos hcov];set val:=eY_use+cdiv (4*p.rU*tc) S3;by_cases hcap_v:val<=cap;swap
   . exact Z0t Z hcap_v (cast_nonneg _)
   rw [cast_sub hcap_v];obtain ⟨htc130,hd_eq⟩:=hbaseCov idx tc d_cov (hp_baseCov ▸ hbc);have hT_cov:((d.filter (fun y=>(tc:R)/S3<=W_Q y)).card:R) <=
       ((cdiv (p.rO*d_cov) S3:ℕ):R)/S3*h5 :=
     (show ((d.filter (fun y=>(tc:R)/S3<=W_Q y)).card:R) <=
       (((O'_class4 N h6 A).filter (fun y=>(tc:R)/S3<=W_Q y)).card:R) by
       exact_mod_cast card_le_card (filter_subset_filter _ h16)).trans
       (hd_eq ▸ exactCoverR3_sound Y h9 hNhi hN htc130 h11 hrO)
   have hlt_T:(d.filter (fun y=>(tc:R)/S3<=W_Q y)).card < d.card:=by
     have hcd_r:((cdiv (p.rO*d_cov) S3:ℕ):R) < (w:R):=(by exact_mod_cast hcov);exact_mod_cast (show ((d.filter (fun y=>(tc:R)/S3<=W_Q y)).card:R) < (d.card:R) by
       linarith [mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hcd_r v1) h15])
   have hrem_pos:0 < (d.filter (fun y=>¬ (tc:R)/S3<=W_Q y)).card:=by
     have hsp:=Z02 d (fun y=>(tc:R)/S3<=W_Q y);omega
   obtain ⟨y₀,hy₀_f⟩:=card_pos.mp hrem_pos;rcases mem_filter.mp hy₀_f with ⟨hy₀,hy₀_lt⟩;have hres:=h10 hy₀ (le_of_lt (not_le.mp hy₀_lt));dsimp only [val];rw [cast_add];exact hres⟩
open Classical in
lemma Z0v {j K N_hi w_num B rq m n W:ℕ}
   (hm:3<=m) (hmn:m<=n) (hN:25000<=m*n) (h9:j<=m*n) (hNhi:m*n<=N_hi)
   (Y:0 < j) (hsq:K=Nat.sqrt j)
   (hr_tail:N_hi < 1009 ^ B) (hrq:N_hi < (qs1000.take (rq+1)).prod)
   (i:y5 m n W) (h6:Finset ℕ)
   (hO_sub:h6 ⊆ O_wild4 (m*n)) (hO_card:h6.card=W)
   (v5:W=(w_num*((m*n)/2))/10000)
   (A D:y4) (hcomp:compatible4 A D=true)
   (baseCov:List (ℕ × ℕ))
   (hbaseCov:∀ (idx:ℕ) tc d_cov,baseCov[idx]?=some (tc,d_cov) ->
     130000000<=tc/\d_cov=exactCoverR3 N_hi tc (cdiv (30*S3) j))
   (h12 :
     ((if A=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) j) < S3 /\
     ((if D=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) j +
       (if D=(false,true)\/D=(true,true) then cdiv (60*S3) (c4 D*j)
        else cdiv (cdiv (15*S3) K+cdiv (90*S3) j) (c4 D))) < S3 /\
     (D.1=true ->
       let D_left:=if D=(true,false) then (false,false) else (true,false)
       kg j (ke j w_num D_left) < S3 /\
       ((if D_left=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) j) < S3))
   {d:Finset ℕ} (h16:d ⊆ O'_class4 (m*n) h6 A)
   {F:Finset (Fin m × Fin n)} (v6:F ⊆ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D)
   (q:Bool)
   (v4:q=true->D.1=true)
   (hnbr_X:∀ u ∈ F,∀ v,v ∈ V_set m n->gridAdj m n u v ->
     v ∈ Z07 m n i.c₁ i.c₂ i.c₃ i.c₄ D\/v ∈ Z09 m n i.c₁ i.c₂ D \/
       (q=true/\v ∈ Z08 m n i.c₃ i.c₄ D))
   (hnbr_Y:∀ u ∈ F \ (if q=true then
       U_slice m n (stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D) (stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D+m)
     else ∅),∀ v,v ∈ V_set m n->gridAdj m n u v ->
       v ∈ Z07 m n i.c₁ i.c₂ i.c₃ i.c₄ D\/v ∈ Z09 m n i.c₁ i.c₂ D)
   (h7_safe:(∀ y ∈ d,¬ 7 ∣ y) \/
     (∀ u ∈ F,∀ v,(hv:v ∈ V_set m n)->gridAdj m n u v->¬ 7 ∣ (i.σ ⟨v,hv⟩).val))
   {w cap:ℕ}
   (v9:(w:R)/S3*((O'_class4 (m*n) h6 A).card:R)<=(d.card:R))
   (hcap:(cap:R)/S3*((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R)<=(F.card:R))
   (p:kj) (hp:p=kk j K w_num B rq baseCov A D)
   (hc:ka) : let eY_use:=if q=true then p.eY7 else p.eY
   let ewX_use:=if q=true then p.ewXLeft else p.ewXPlain
   ((kl w p.rO p.rU p.eX eY_use ewX_use p.ewY p.baseCov cap hc:R)/S3) *
       ((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R) <=
     ((nbrSet i.σ d ∩ F).card:R) := @Z0v_box.down j K N_hi w_num B rq m n W hm hmn hN h9 hNhi Y hsq hr_tail hrq i h6 hO_sub hO_card v5 A D hcomp baseCov hbaseCov h12 d h16 F v6 q v4 hnbr_X hnbr_Y h7_safe w cap v9 hcap p hp hc
open Classical in
private noncomputable def Z0w_box : PLift (
  ∀ {d j h13 w_num Q rq m n W:ℕ}
   (_hm:3<=m) (_hmn:m<=n) (_hN:25000<=m*n) (_Y:d<=m*n) (_hNhi:m*n<=h13)
   (_J:0 < d) (_hsq:j=Nat.sqrt d)
   (_h5:h13 < 1009 ^ Q) (_hrq:h13 < (qs1000.take (rq+1)).prod)
   (i:y5 m n W) (x:Finset ℕ)
   (_h4:x ⊆ O_wild4 (m*n)) (_S:x.card=W)
   (_I:W=(w_num*((m*n)/2))/10000)
   (A D:y4) (_hcomp:compatible4 A D=true)
   (baseCov:List (ℕ × ℕ))
   (_h3:∀ (idx:ℕ) tc d_cov,baseCov[idx]?=some (tc,d_cov) ->
     130000000<=tc/\d_cov=exactCoverR3 h13 tc (cdiv (30*S3) d))
   (_H:((if A=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) d) < S3 /\
     ((if D=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) d +
       (if D=(false,true)\/D=(true,true) then cdiv (60*S3) (c4 D*d)
        else cdiv (cdiv (15*S3) j+cdiv (90*S3) d) (c4 D))) < S3 /\
     (D.1=true ->
       let D_left:=if D=(true,false) then (false,false) else (true,false)
       kg d (ke d w_num D_left) < S3 /\
       ((if D_left=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) d) < S3))
   {F:ℕ} {knots:List kb}
   (_hchk:kn (kk d j w_num Q rq baseCov A D) F knots=true)
   (e:Finset ℕ) (_P:e ⊆ O'_class4 (m*n) x A),
  ((e.card:R)/((O'_class4 (m*n) x A).card:R) - (F:R)/S3) *
       ((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R) <=
     ((nbrSet i.σ e ∩ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R)) :=
  ⟨fun {d j h13 w_num Q rq m n W} hm hmn hN Y hNhi J hsq h5 hrq i x h4 S I A D hcomp baseCov h3 H {F} {knots} hchk e P => by
 generalize hp:kk d j w_num Q rq baseCov A D=p at hchk;have w:p=kk d j w_num Q rq baseCov A D:=hp.symm;have hp_rO:p.rO=kd d w_num A:=congrArg kj.rO w;have hp_rU:p.rU=kf d j w_num D:=congrArg kj.rU w;have hp_f7A:p.f7A=kg d (kd d w_num A):=congrArg kj.f7A w;have hp_u0:p.u0=S3 - kg d (kf d j w_num D) -
     cdiv (cdiv (cdiv (15*S3) j+cdiv (90*S3) d) (c4 D)*kf d j w_num D) S3 :=
   congrArg kj.u0 w
 have hp_u1:p.u1=(S3/7) -
     cdiv (cdiv (cdiv (15*S3) j+cdiv (150*S3) d) (c4 D)*kf d j w_num D) S3 -
     cdiv (30*kf d j w_num D) d :=
   congrArg kj.u1 w
 have E:D.1=false->p.eY7=p.eY/\p.ewXLeft=p.ewXPlain:=fun hDf=>by
   rw [w];dsimp only [kk];have hnf:¬ (D=(true,false)\/D=(true,true)):=by
     rcases D with ⟨⟨⟩,⟨⟩⟩ <;> simp at hDf ⊢
   rw [if_neg hnf,if_neg hnf];exact ⟨rfl,rfl⟩
 have h_eY7_eq:(if D.1=true then p.eY7 else p.eY)=p.eY7:=by
   cases hD1:D.1
   . rw [if_neg (by decide),(E hD1).1]
   . rw [if_pos rfl]
 have h10:(if D.1=true then p.ewXLeft else p.ewXPlain)=p.ewXLeft:=by
   cases hD1:D.1
   . rw [if_neg (by decide),(E hD1).2]
   . rw [if_pos rfl]
 clear hp;set U_c:=((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R);set B:=((O'_class4 (m*n) x A).card:R);have hS3:(0:R) < S3:=ko;have L:0<=U_c:=cast_nonneg _;have h15:0<=B:=cast_nonneg _;have hO'_sub:O'_class4 (m*n) x A ⊆ parityClass4 (m*n) true A:=by
   dsimp [O'_class4];split_ifs <;> [exact sdiff_subset;exact (fun _ h=>h)]
 have hrO:(c4 A:R)/30*((m*n:ℕ):R)<=(kd d w_num A:R)/S3*B :=
   kw hN Y J h4 (S.trans I) A H.1
 have hrU:(c4 D:R)/30*((m*n:ℕ):R)<=(kf d j w_num D:R)/S3*U_c :=
   kz hm hmn hN Y J hsq i I D H.2.1
 have T:0 < B:=Z0c (by omega:0 < m*n) h15 hrO;have hUc_pos:0 < U_c:=Z0c (by omega:0 < m*n) L hrU;have hTA_le1:(e.card:R)/B<=1:=(div_le_one T).mpr (by dsimp only [B];exact_mod_cast card_le_card P);dsimp only [kn] at hchk;simp only [Bool.and_eq_true,decide_eq_true_eq] at hchk;rcases hchk with ⟨heps_pos,hknots⟩;let h14:=((e.card:R)/B - (F:R)/S3)*U_c <=
   ((nbrSet i.σ e ∩ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R)
 have hT_n7_lb:∀ {q:ℕ},(q:R)/S3<=(e.card:R)/B->p.f7A < q ->
     (((q - p.f7A:ℕ):R)/S3)*B<=((e.filter (fun y=>¬ 7 ∣ y)).card:R):=by
   intro q hcur hlt;have hf7:=hp_f7A ▸ Z00 Y J hO'_sub h15 hrO;have hsp:=Z02 e (fun y=>7 ∣ y)
   have h7_le:((e.filter (fun y=>7 ∣ y)).card:R)<=(p.f7A:R)/S3*B :=
     (by exact_mod_cast card_le_card (filter_subset_filter _ P) :
       ((e.filter (fun y=>7 ∣ y)).card:R)<=_).trans hf7
   have hT_r:(q:R)/S3*B<=(e.card:R):=(le_div_iff₀ T).mp hcur
   have:((e.filter (fun y=>¬ 7 ∣ y)).card:R)=(e.card:R) - ((e.filter (fun y=>7 ∣ y)).card:R):=by
     have:(e.filter (fun y=>¬ 7 ∣ y)).card=e.card - (e.filter (fun y=>7 ∣ y)).card:=by omega
     rw [this,cast_sub (card_filter_le _ _)]
   rw [cast_sub hlt.le,sub_div,sub_mul];linarith
 have h12:∀ (q:ℕ) (kc:kb),(q:R)/S3<=(e.card:R)/B ->
     ∃ k:ℕ,km p F q kc=min S3 (k+F) /\
       (k:R)/S3*U_c<=((nbrSet i.σ e ∩ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R):=by
   intro q kc hcur;have hu:=Z06 hm hmn hN Y J hsq i D hrU;rcases hu with ⟨h6,U,hU_disj,h18,h19⟩;rw [← hp_u0] at h18;rw [← hp_u1] at h19;have G:=Z0r hN i D;dsimp only at G;have K:=Z0q i D;set U7:=U_slice m n (stripVStart i.c₁ i.c₂ i.c₃ i.c₄ D) (stripCut7 i.d01 i.d00 i.d10 i.d11 D);set Un7:=U_slice m n (stripCut7 i.d01 i.d00 i.d10 i.d11 D+m) (stripUEnd (m*n) i.c₁ i.c₂ i.c₃ i.c₄ m D);have Z:∀ {U_s:Finset (Fin m × Fin n)} {h11:ℕ} (kc_s:ka)
       (h17:U_s ⊆ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D)
       (hcap_s:(h11:R)/S3*U_c<=(U_s.card:R)),
       ((if p.f7A < q then kl (q - p.f7A) p.rO p.rU p.eX p.eY7 p.ewXLeft p.ewY p.baseCov h11 kc_s else 0:ℕ):R)/S3*U_c <=
         ((nbrSet i.σ e ∩ U_s).card:R):=by
     intro U_s h11 kc_s h17 hcap_s;by_cases hlt:p.f7A < q
     . rw [if_pos hlt];set T_n7:=e.filter (fun y=>¬ 7 ∣ y)
       have hh:=Z0v hm hmn hN Y hNhi J hsq h5 hrq i x h4 S I
         A D hcomp baseCov h3 H ((filter_subset _ _).trans P) h17 D.1 id
         (fun u hu=>K.1 u (h17 hu))
         (fun u hu=>K.2.1 u (mem_sdiff.mpr ⟨h17 (mem_sdiff.mp hu).1,(mem_sdiff.mp hu).2⟩))
         (Or.inl fun y hy=>(mem_filter.mp hy).2)
         (hT_n7_lb hcur hlt) hcap_s p w kc_s
       dsimp only at hh;rw [h_eY7_eq,h10] at hh;have hsub_nbr:nbrSet i.σ T_n7 ⊆ nbrSet i.σ e:=fun u hu=>by
         rcases mem_filter.mp hu with ⟨huU,y,hy,hcop⟩;exact mem_filter.mpr ⟨huU,y,(mem_filter.mp hy).1,hcop⟩
       exact hh.trans (by exact_mod_cast card_le_card (Finset.inter_subset_inter_right hsub_nbr))
     . rw [if_neg hlt];simp
   cases kc with
   | s c0 c1 =>
     set h0:=kl q p.rO p.rU p.eX p.eY p.ewXPlain p.ewY p.baseCov p.u0 c0;set h1:=if p.f7A < q then kl (q - p.f7A) p.rO p.rU p.eX p.eY7 p.ewXLeft p.ewY p.baseCov p.u1 c1 else 0;refine ⟨h0+h1,rfl,?_⟩;have hh0:(h0:R)/S3*U_c<=((nbrSet i.σ e ∩ Un7).card:R):=by
       have h:=Z0v hm hmn hN Y hNhi J hsq h5 hrq i x h4 S I
         A D hcomp baseCov h3 H P U false (fun h=>absurd h (by decide))
         (fun u hu v hvV h8=>by rcases G u hu v hvV h8 with ⟨h1 | h2,_⟩;exact .inl h1;exact .inr (.inl h2))
         (fun u hu v hvV h8=>(G u (mem_sdiff.mp hu).1 v hvV h8).1)
         (Or.inr fun u hu v hvV h8=>(G u hu v hvV h8).2)
         ((le_div_iff₀ T).mp hcur) h18 p w c0
       dsimp only at h;exact h
     have hh1:=Z c1 h6 h19;have hdisj_i:Disjoint (nbrSet i.σ e ∩ U7) (nbrSet i.σ e ∩ Un7) :=
       disjoint_left.mpr fun u h1 h2=>disjoint_left.mp hU_disj (mem_inter.mp h1).2 (mem_inter.mp h2).2
     have hcard_i:(nbrSet i.σ e ∩ U7).card+(nbrSet i.σ e ∩ Un7).card<=(nbrSet i.σ e ∩ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:=by
       rw [← card_union_of_disjoint hdisj_i];exact card_le_card (union_subset (inter_subset_inter_left h6) (inter_subset_inter_left U))
     calc (((h0+h1:ℕ):R)/S3*U_c)
         = (h0:R)/S3*U_c+(h1:R)/S3*U_c:=by rw [cast_add,add_div,add_mul]
       _<=((nbrSet i.σ e ∩ Un7).card:R)+((nbrSet i.σ e ∩ U7).card:R):=add_le_add hh0 hh1
       _<=_:=by rw [add_comm];exact_mod_cast hcard_i
   | a ca=>exact ⟨_,rfl,Z ca (fun _ h=>h) (by rw [div_self hS3.ne',one_mul])⟩
 by_cases hG:h14
 . exact hG
 . have hinit:h14\/(F < S3/\(F:R)/S3<=(e.card:R)/B):=by
     have h9:0 < (e.card:R)/B - (F:R)/S3:=by
       by_contra hle;push Not at hle;exact hG ((mul_nonpos_of_nonpos_of_nonneg hle L).trans (cast_nonneg _))
     exact .inr ⟨by exact_mod_cast (div_lt_one hS3).mp (by linarith:(F:R)/S3 < 1),le_of_lt (sub_pos.mp h9)⟩
   have hfold:∀ (ks:List kb) (q:ℕ),
       (h14\/(q < S3/\(q:R)/S3<=(e.card:R)/B)) ->
       (h14\/(ks.foldl (km p F) q < S3/\((ks.foldl (km p F) q:ℕ):R)/S3<=(e.card:R)/B)):=by
     intro ks;induction ks with
     | nil=>exact fun _ hc=>hc
     | cons kc ks' ih =>
       intro q hc;apply ih;rcases hc with hg | ⟨_,hcur_le⟩
       . exact .inl hg
       . obtain ⟨k,hstep_eq,h7⟩:=h12 q kc hcur_le;rw [hstep_eq];by_cases hS3_le:S3<=k+F
         . have hdiv:1 - (F:R)/S3<=(k:R)/S3:=by
             rw [sub_le_iff_le_add,← add_div,one_le_div hS3];exact_mod_cast hS3_le
           exact .inl ((y2 (sub_le_sub_right hTA_le1 _) L).trans
             ((y2 hdiv L).trans h7))
         . have h16:k+F < S3:=by omega
           rw [min_eq_right h16.le];refine .inr ⟨h16,?_⟩;by_contra hgt;push Not at hgt;have h2:(e.card:R)/B - (F:R)/S3 < (k:R)/S3:=by
             have:(e.card:R)/B < ((k:R)+(F:R))/S3:=by exact_mod_cast hgt
             rw [add_div] at this;linarith
           exact hG (le_of_lt ((mul_lt_mul_of_pos_right h2 hUc_pos).trans_le h7))
   rcases hfold knots F hinit with hg | ⟨hlt,_⟩
   . exact hg
   . exfalso;omega⟩
open Classical in
lemma Z0w {d j h13 w_num Q rq m n W:ℕ}
   (hm:3<=m) (hmn:m<=n) (hN:25000<=m*n) (Y:d<=m*n) (hNhi:m*n<=h13)
   (J:0 < d) (hsq:j=Nat.sqrt d)
   (h5:h13 < 1009 ^ Q) (hrq:h13 < (qs1000.take (rq+1)).prod)
   (i:y5 m n W) (x:Finset ℕ)
   (h4:x ⊆ O_wild4 (m*n)) (S:x.card=W)
   (I:W=(w_num*((m*n)/2))/10000)
   (A D:y4) (hcomp:compatible4 A D=true)
   (baseCov:List (ℕ × ℕ))
   (h3:∀ (idx:ℕ) tc d_cov,baseCov[idx]?=some (tc,d_cov) ->
     130000000<=tc/\d_cov=exactCoverR3 h13 tc (cdiv (30*S3) d))
   (H :
     ((if A=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) d) < S3 /\
     ((if D=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) d +
       (if D=(false,true)\/D=(true,true) then cdiv (60*S3) (c4 D*d)
        else cdiv (cdiv (15*S3) j+cdiv (90*S3) d) (c4 D))) < S3 /\
     (D.1=true ->
       let D_left:=if D=(true,false) then (false,false) else (true,false)
       kg d (ke d w_num D_left) < S3 /\
       ((if D_left=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) d) < S3))
   {F:ℕ} {knots:List kb}
   (hchk:kn (kk d j w_num Q rq baseCov A D) F knots=true)
   (e:Finset ℕ) (P:e ⊆ O'_class4 (m*n) x A) : ((e.card:R)/((O'_class4 (m*n) x A).card:R) - (F:R)/S3) *
       ((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R) <=
     ((nbrSet i.σ e ∩ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R) := @Z0w_box.down d j h13 w_num Q rq m n W hm hmn hN Y hNhi J hsq h5 hrq i x h4 S I A D hcomp baseCov h3 H F knots hchk e P
structure Z0x where
 N_lo:ℕ
 sq_lo:ℕ
 sq8_lo:ℕ
 N_hi:ℕ
 w_num:ℕ
 q_ub:ℕ
 q_lo:ℕ
 p_lb:ℕ
 q_N_ub:ℕ
 q_N_lo1:ℕ
 r_tail:ℕ
 rq:ℕ
 cov_taus:List ℕ
 pairs:List (ℕ × List kb)
def Z0y (c e w_num:ℕ) (A D:y4):Bool :=
 decide (((if A=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) c) < S3) &&
 decide (((if D=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) c +
   (if D=(false,true)\/D=(true,true) then cdiv (60*S3) (c4 D*c)
    else cdiv (cdiv (15*S3) e+cdiv (90*S3) c) (c4 D))) < S3) &&
 (!D.1 ||
   let d:=if D=(true,false) then (false,false) else (true,false)
   decide (kg c (ke c w_num d) < S3) &&
   decide (((if d=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) c) < S3))
lemma Z0z {c d w_num:ℕ} {A D:y4}
   (h:Z0y c d w_num A D=true) :
   ((if A=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) c) < S3 /\
   ((if D=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) c +
     (if D=(false,true)\/D=(true,true) then cdiv (60*S3) (c4 D*c)
      else cdiv (cdiv (15*S3) d+cdiv (90*S3) c) (c4 D))) < S3 /\
   (D.1=true ->
     let D_left:=if D=(true,false) then (false,false) else (true,false)
     kg c (ke c w_num D_left) < S3 /\
     ((if D_left=(false,false) then cdiv (15*((w_num*S3)/10000)) 8 else 0)+cdiv (30*S3) c) < S3):=by
 dsimp only [Z0y] at h;simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h;refine ⟨h.1.1,h.1.2,fun e=>?_⟩
 rcases h.2 with hF | ⟨h3,h4⟩
 . simp [e] at hF
 . exact ⟨h3,h4⟩
def Z10 (h d w_num e j:ℕ) (c:List (ℕ × ℕ))
   (A D:y4) (i:ℕ × List kb):Bool :=
 Z0y h d w_num A D && decide (i.1<=S3) &&
 kn (kk h d w_num e j c A D) i.1 i.2
def Z11 (r:Z0x):Bool :=
 match r.pairs with
 | [p0,p1,p2,p3,p4,p5,p6,p7,p8] =>
   checkPrimeBounds r.N_lo r.sq_lo r.sq8_lo r.N_hi r.w_num r.q_ub r.q_lo r.p_lb r.q_N_ub r.q_N_lo1 &&
   decide (r.N_hi < 1009 ^ r.r_tail) &&
   decide (r.N_hi < (qs1000.take (r.rq+1)).prod) &&
   r.cov_taus.all (fun h=>decide (130000000<=h)) &&
   let c:=r.cov_taus.map (fun h=>(h,exactCoverR3 r.N_hi h (cdiv (30*S3) r.N_lo)))
   let e:=(r.w_num*S3)/10000
   decide (15*e<=3*S3) &&
   Z10 r.N_lo r.sq_lo r.w_num r.r_tail r.rq c (false,false) (false,false) p0 &&
   Z10 r.N_lo r.sq_lo r.w_num r.r_tail r.rq c (false,false) (true,false) p1 &&
   Z10 r.N_lo r.sq_lo r.w_num r.r_tail r.rq c (false,false) (false,true) p2 &&
   Z10 r.N_lo r.sq_lo r.w_num r.r_tail r.rq c (false,false) (true,true) p3 &&
   Z10 r.N_lo r.sq_lo r.w_num r.r_tail r.rq c (true,false) (false,false) p4 &&
   Z10 r.N_lo r.sq_lo r.w_num r.r_tail r.rq c (true,false) (false,true) p5 &&
   Z10 r.N_lo r.sq_lo r.w_num r.r_tail r.rq c (false,true) (false,false) p6 &&
   Z10 r.N_lo r.sq_lo r.w_num r.r_tail r.rq c (false,true) (true,false) p7 &&
   Z10 r.N_lo r.sq_lo r.w_num r.r_tail r.rq c (true,true) (false,false) p8 &&
   let d :=
     cdiv ((3*S3 - 15*e)*p0.1) (15*S3) +
     cdiv (3*p1.1) 15+cdiv p2.1 15+cdiv p3.1 15 +
     cdiv (3*p4.1) 15+cdiv p5.1 15 +
     cdiv p6.1 15+cdiv p7.1 15+cdiv p8.1 15
   decide (d+cdiv (4*S3) r.sq_lo+cdiv (104*S3) r.N_lo<=e)
 | _=>false
lemma Z12 (g:y4->y4->R) :
   (∑ A:y4,∑ D:y4,if compatible4 A D=true then g A D else 0) =
     g (false,false) (false,false)+g (false,false) (true,false) +
     g (false,false) (false,true)+g (false,false) (true,true) +
     g (true,false) (false,false)+g (true,false) (false,true) +
     g (false,true) (false,false)+g (false,true) (true,false) +
     g (true,true) (false,false):=by
 simp only [sum_mask4,compatible4];norm_num;ring
lemma Z13 {N d c:ℕ} {e:R}
   (j:e=(N:R)/2*((c:R)/15)) :
   ((d:R)/S3)*e<=((cdiv (c*d) 15:ℕ):R)/S3*((N:R)/2):=by
 have i:(0:R) < S3:=ko;have h:=cdiv_ge (a:=c*d) (b:=15) (by decide);rw [j]
 calc ((d:R)/S3)*((N:R)/2*((c:R)/15))
     = (((c*d:ℕ):R)/15)/S3*((N:R)/2):=by rw [cast_mul];ring
   _<=_:=y2 (y0 h i.le) (div_nonneg (cast_nonneg N) (by norm_num))
lemma Z14 {N W d c:ℕ}
   (hW_lb:((d:R)/S3)*((N:R)/2) - 2<=(W:R))
   (h:15*d<=3*S3) (j:c<=S3) :
   ((c:R)/S3)*((N:R)/2*((3:R)/15) - (W:R)) <=
     ((cdiv ((3*S3 - 15*d)*c) (15*S3):ℕ):R)/S3*((N:R)/2)+2:=by
 have e:(0:R) < S3:=ko;have i:=cdiv_ge (a:=(3*S3 - 15*d)*c) (b:=15*S3)
   (Nat.mul_pos (by decide) (by norm_num [S3]:0 < S3))
 have hp0_r:(c:R)/S3<=1:=(div_le_one e).mpr (by exact_mod_cast j);have hp0_nn:0<=(c:R)/S3:=div_nonneg (cast_nonneg _) e.le;have hm_le:(N:R)/2*((3:R)/15) - (W:R) <=
     (((3*S3 - 15*d:ℕ):R)/(15*(S3:R)))*((N:R)/2)+2:=by
   rw [cast_sub h];have hfrac:((3*(S3:R) - 15*(d:R))/(15*(S3:R)))*((N:R)/2) =
       (N:R)/2*((3:R)/15) - ((d:R)/S3)*((N:R)/2):=by
     field_simp [e.ne']
   push_cast;linarith
 have h1:((c:R)/S3)*((N:R)/2*((3:R)/15) - (W:R)) <=
     ((c:R)/S3)*((((3*S3 - 15*d:ℕ):R)/(15*(S3:R)))*((N:R)/2))+((c:R)/S3)*2:=by
   calc _<=((c:R)/S3)*((((3*S3 - 15*d:ℕ):R)/(15*(S3:R)))*((N:R)/2)+2):=by gcongr
     _=_:=by ring
 have h2:((c:R)/S3)*((((3*S3 - 15*d:ℕ):R)/(15*(S3:R)))*((N:R)/2)) <=
     ((cdiv ((3*S3 - 15*d)*c) (15*S3):ℕ):R)/S3*((N:R)/2):=by
   calc _=((((3*S3 - 15*d)*c:ℕ):R)/((15*S3:ℕ):R))/S3*((N:R)/2):=by
         rw [cast_mul,cast_mul];push_cast;ring
     _<=_:=y2 (y0 i e.le) (div_nonneg (cast_nonneg N) (by norm_num))
 linarith
noncomputable def Z15 (i h q k u c d e j:ℕ) (A D:y4):R :=
 match A,D with
 | (false,false),(false,false)=>(i:R)/S3
 | (false,false),(true,false)=>(h:R)/S3
 | (false,false),(false,true)=>(q:R)/S3
 | (false,false),(true,true)=>(k:R)/S3
 | (true,false),(false,false)=>(u:R)/S3
 | (true,false),(false,true)=>(c:R)/S3
 | (false,true),(false,false)=>(d:R)/S3
 | (false,true),(true,false)=>(e:R)/S3
 | (true,true),(false,false)=>(j:R)/S3
 | _,_=>0
private noncomputable def Z16_box : PLift (
  ∀ {d c w_num m n I H S K L P F E J:ℕ}
   (_v8:m<=n) (_v9:d<=m*n) (_Q:0 < d) (_q:0 < c)
   (_B:c*c<=d) (_x:w_num<=1999)
   (_G:15*((w_num*S3)/10000)<=3*S3) (_v7:I<=S3)
   (_k:cdiv ((3*S3 - 15*((w_num*S3)/10000))*I) (15*S3) +
     cdiv (3*H) 15+cdiv S 15+cdiv K 15 +
     cdiv (3*L) 15+cdiv P 15 +
     cdiv F 15+cdiv E 15+cdiv J 15 +
     cdiv (4*S3) c+cdiv (104*S3) d<=(w_num*S3)/10000),
  (∑ A:y4,∑ D:y4,
       if compatible4 A D=true then
         Z15 I H S K L P F E J A D*M_tilde4 (m*n) ((w_num*((m*n)/2))/10000) A D
       else 0)+2*(m:R)+48<=(((w_num*((m*n)/2))/10000:ℕ):R)) :=
  ⟨fun {d c w_num m n I H S K L P F E J} v8 v9 Q q B x G v7 k => by
 set N:=m*n;set W:=(w_num*(N/2))/10000;set j:=(w_num*S3)/10000;have h9:(0:R) < S3:=ko;have v:((j:R)/S3)*((N:R)/2) - 2<=(W:R):=by
   have h1:(j:R)/S3<=(w_num:R)/10000:=by
     rw [div_le_div_iff₀ h9 (by norm_num)];exact_mod_cast div_mul_le_self (w_num*S3) 10000
   have h2:(w_num:R)*((N/2:ℕ):R) < 10000*((W:R)+1):=by
     have v1:w_num*(N/2) < 10000*(W+1):=by
       have:=Nat.div_add_mod (w_num*(N/2)) 10000
       have:=mod_lt (w_num*(N/2)) (by decide:0 < 10000);omega
     exact_mod_cast v1
   have h3:(N:R)/2<=((N/2:ℕ):R)+1/2:=by
     have:N<=2*(N/2)+1:=by omega
     have:(N:R)<=2*((N/2:ℕ):R)+1:=by exact_mod_cast this
     linarith
   have h4:(w_num:R)/10000*((N:R)/2)<=(w_num:R)/10000*(((N/2:ℕ):R)+1/2) :=
     y3 h3 (by positivity)
   have h5:(w_num:R)/10000*(((N/2:ℕ):R)+1/2) < (W:R)+1+(w_num:R)/20000:=by
     have h2':(w_num:R)/10000*((N/2:ℕ):R) < (W:R)+1:=(by linarith);linarith
   have h6:(w_num:R)/20000<=1:=by
     have:(w_num:R)<=1999:=by exact_mod_cast x
     linarith
   have h7:((j:R)/S3)*((N:R)/2)<=(w_num:R)/10000*((N:R)/2) :=
     y2 h1 (div_nonneg (cast_nonneg N) (by norm_num:(0:R)<=2))
   linarith
 have h:=Z12 (fun A D=>Z15 I H S K L P F E J A D*M_tilde4 N W A D)
 dsimp only [Z15] at h;have v4:=Z14 v G v7;have v3:M_tilde4 N W (false,false) (false,false)=(N:R)/2*((3:R)/15) - (W:R):=by
   dsimp [M_tilde4,M_flow4,Mp];simp;norm_num
 rw [← v3] at v4;have e:∀ (A D:y4) (m_num pe:ℕ),M_tilde4 N W A D=(N:R)/2*((m_num:R)/15) ->
     ((pe:R)/S3)*M_tilde4 N W A D<=((cdiv (m_num*pe) 15:ℕ):R)/S3*((N:R)/2) :=
   fun _ _ _ _ hM=>Z13 hM
 have ht1:=e (false,false) (true,false) 3 H (by dsimp [M_tilde4,M_flow4,Mp];simp;norm_num);have Z:=e (false,false) (false,true) 1 S (by dsimp [M_tilde4,M_flow4,Mp];simp;norm_num);have T:=e (false,false) (true,true) 1 K (by dsimp [M_tilde4,M_flow4,Mp];simp;norm_num);have v6:=e (true,false) (false,false) 3 L (by dsimp [M_tilde4,M_flow4,Mp];simp;norm_num);have U:=e (true,false) (false,true) 1 P (by dsimp [M_tilde4,M_flow4,Mp];simp;norm_num);have h8:=e (false,true) (false,false) 1 F (by dsimp [M_tilde4,M_flow4,Mp];simp;norm_num);have Y:=e (false,true) (true,false) 1 E (by dsimp [M_tilde4,M_flow4,Mp];simp;norm_num);have v5:=e (true,true) (false,false) 1 J (by dsimp [M_tilde4,M_flow4,Mp];simp;norm_num);have y:2*(m:R)<=((cdiv (4*S3) c:ℕ):R)/S3*((N:R)/2):=by
   have w:m*c<=N:=by
     have h1:(m*c)*(m*c)<=N*N:=by
       calc (m*c)*(m*c)=(m*m)*(c*c):=by ring
         _<=(m*n)*N:=Nat.mul_le_mul (Nat.mul_le_mul_left m v8) (B.trans v9)
     by_contra v1;have:N+1<=m*c:=by omega
     nlinarith
   exact k8 q (by omega) (by rw [show (2:R)*(2*m)*c=4*((m*c:ℕ):R) by rw [cast_mul];ring];exact y3 (by exact_mod_cast w) (by norm_num))
 have v2:(52:R)<=((cdiv (104*S3) d:ℕ):R)/S3*((N:R)/2) :=
   k8 Q (by omega) (by exact_mod_cast (by omega:2*52*d<=104*N))
 have i:((cdiv ((3*S3 - 15*j)*I) (15*S3) +
     cdiv (3*H) 15+cdiv S 15+cdiv K 15 +
     cdiv (3*L) 15+cdiv P 15 +
     cdiv F 15+cdiv E 15+cdiv J 15 +
     cdiv (4*S3) c+cdiv (104*S3) d:ℕ):R)/S3*((N:R)/2)<=(j:R)/S3*((N:R)/2) :=
   y2 (y0 (by exact_mod_cast k) h9.le)
     (div_nonneg (cast_nonneg N) (by norm_num))
 simp only [cast_add,add_div,add_mul,one_mul] at i Z T U h8 Y v5;have u:(∑ A:y4,∑ D:y4,
     if compatible4 A D=true then Z15 I H S K L P F E J A D*M_tilde4 N W A D else 0) <=
     ((cdiv ((3*S3 - 15*j)*I) (15*S3):ℕ):R)/S3*((N:R)/2) +
     ((cdiv (3*H) 15:ℕ):R)/S3*((N:R)/2) +
     ((cdiv S 15:ℕ):R)/S3*((N:R)/2) +
     ((cdiv K 15:ℕ):R)/S3*((N:R)/2) +
     ((cdiv (3*L) 15:ℕ):R)/S3*((N:R)/2) +
     ((cdiv P 15:ℕ):R)/S3*((N:R)/2) +
     ((cdiv F 15:ℕ):R)/S3*((N:R)/2) +
     ((cdiv E 15:ℕ):R)/S3*((N:R)/2) +
     ((cdiv J 15:ℕ):R)/S3*((N:R)/2)+2:=by
   dsimp only [Z15];rw [h];linarith only [v4,ht1,Z,T,v6,U,h8,Y,v5]
 linarith only [u,y,v2,i,v]⟩
lemma Z16 {d c w_num m n I H S K L P F E J:ℕ}
   (v8:m<=n) (v9:d<=m*n) (Q:0 < d) (q:0 < c)
   (B:c*c<=d) (x:w_num<=1999)
   (G:15*((w_num*S3)/10000)<=3*S3) (v7:I<=S3)
   (k:cdiv ((3*S3 - 15*((w_num*S3)/10000))*I) (15*S3) +
     cdiv (3*H) 15+cdiv S 15+cdiv K 15 +
     cdiv (3*L) 15+cdiv P 15 +
     cdiv F 15+cdiv E 15+cdiv J 15 +
     cdiv (4*S3) c+cdiv (104*S3) d<=(w_num*S3)/10000) : (∑ A:y4,∑ D:y4,
       if compatible4 A D=true then
         Z15 I H S K L P F E J A D*M_tilde4 (m*n) ((w_num*((m*n)/2))/10000) A D
       else 0)+2*(m:R)+48<=(((w_num*((m*n)/2))/10000:ℕ):R) := @Z16_box.down d c w_num m n I H S K L P F E J v8 v9 Q q B x G v7 k
set_option maxHeartbeats 800000 in
open Classical in
private noncomputable def Z17_box : PLift (
  ∀ (r:Z0x) (_u:Z11 r=true)
   {m n:ℕ} (_hm:3<=m) (_h1:m<=n) (_hlo:r.N_lo<=m*n) (_hhi:m*n<=r.N_hi),
  ∃ f:Fin m × Fin n ≃ Fin (m*n),
     ∀ p q:Fin m × Fin n,gridAdj m n p q->Nat.Coprime ((f p:ℕ)+1) ((f q:ℕ)+1)) :=
  ⟨fun r u {m n} hm h1 hlo hhi => by
 dsimp only [Z11] at u;have ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,hps⟩ :
     ∃ p0 p1 p2 p3 p4 p5 p6 p7 p8,r.pairs=[p0,p1,p2,p3,p4,p5,p6,p7,p8]:=by
   match h:r.pairs with
   | [p0,p1,p2,p3,p4,p5,p6,p7,p8]=>exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,rfl⟩
   | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] | [_,_,_,_,_,_,_] | [_,_,_,_,_,_,_,_] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
     rw [h] at u;simp at u
 rw [hps] at u;dsimp only at u;simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at u;rcases u with ⟨h7,hrtail,hrq,P,hw_le,
   J,h4,h2,T,Z,h3,h5,S,h6,L⟩
 have B:25000<=r.N_lo/\r.sq_lo=Nat.sqrt r.N_lo/\r.sq_lo*r.sq_lo<=r.N_lo/\r.w_num<=1999:=by
   have E:=h7;dsimp only [checkPrimeBounds] at E;simp only [decide_eq_true_eq] at E;exact ⟨E.1,eq_nat_sqrt E.2.2.1 E.2.2.2.1,E.2.2.1,
     E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
 obtain ⟨hNlo25,hsq,hsq_le,h8⟩:=B;have hpb:=prime_bounds_sound hm h1 hlo hhi h7;dsimp only at hpb;rcases hpb with ⟨hN,hW65,hm2W,hWN,hWEw,hWOw,hEhi⟩;set N:=m*n;set W:=(r.w_num*(N/2))/10000;obtain ⟨k,I,y⟩:=exists_subset_card_eq hWOw;obtain ⟨i⟩:=k9 hm h1 hN hWN hm2W hWEw hEhi;set j:=r.cov_taus.map (fun tc=>(tc,exactCoverR3 r.N_hi tc (cdiv (30*S3) r.N_lo)))
 have H:0 < r.N_lo:=(by omega);have K:∀ (idx:ℕ) tc G,j[idx]?=some (tc,G) ->
     130000000<=tc/\G=exactCoverR3 r.N_hi tc (cdiv (30*S3) r.N_lo):=by
   intro idx tc G v;dsimp only [j] at v;rw [getElem?_map] at v;cases htc:r.cov_taus[idx]? with
   | none=>rw [htc] at v;cases v
   | some tc' =>
     rw [htc] at v;cases v;exact ⟨decide_eq_true_eq.mp (all_eq_true.mp P _ (List.mem_of_getElem? htc)),rfl⟩
 dsimp only [Z10] at J h4 h2 T Z h3 h5 S h6;simp only [Bool.and_eq_true,decide_eq_true_eq] at J h4 h2 T Z h3 h5 S h6;let ε:y4->y4->R:=Z15 p0.1 p1.1 p2.1 p3.1 p4.1 p5.1 p6.1 p7.1 p8.1;have hS3:(0:R) < S3:=ko;have hε_bounds:∀ A D,compatible4 A D=true->0<=ε A D/\ε A D<=1:=fun A D _=>by
   have hb:∀ {x:ℕ},x<=S3->0<=(x:R)/S3/\(x:R)/S3<=1:=fun hx =>
     ⟨div_nonneg (cast_nonneg _) hS3.le,(div_le_one hS3).mpr (by exact_mod_cast hx)⟩
   rcases A with ⟨⟨⟩,⟨⟩⟩ <;> rcases D with ⟨⟨⟩,⟨⟩⟩ <;> dsimp only [ε,Z15] <;>
     first | exact ⟨le_rfl,zero_le_one⟩ | exact hb J.1.2 | exact hb h4.1.2 | exact hb h2.1.2 |
       exact hb T.1.2 | exact hb Z.1.2 | exact hb h3.1.2 | exact hb h5.1.2 | exact hb S.1.2 | exact hb h6.1.2
 have U:∀ D A:y4,compatible4 A D=true->∀ F ⊆ O'_class4 N k A,
     ((F.card:R)/((O'_class4 N k A).card:R) - ε A D)*((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R) <=
       ((nbrSet i.σ F ∩ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D).card:R):=fun D A d F e=>by
   have w:∀ {A' D':y4} {pr:ℕ × List kb},Z0y r.N_lo r.sq_lo r.w_num A' D'=true ->
       kn (kk r.N_lo r.sq_lo r.w_num r.r_tail r.rq j A' D') pr.1 pr.2=true ->
       compatible4 A' D'=true->F ⊆ O'_class4 N k A' ->
       ((F.card:R)/((O'_class4 N k A').card:R) - (pr.1:R)/S3)*((U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D').card:R) <=
         ((nbrSet i.σ F ∩ U_strip4 m n i.c₁ i.c₂ i.c₃ i.c₄ D').card:R) :=
     fun {A' D' _} hso hcp hc' hTs=>Z0w hm h1 hN hlo hhi H hsq hrtail hrq i k I y rfl A' D' hc' j K (Z0z hso) hcp F hTs
   rcases A with ⟨⟨⟩,⟨⟩⟩ <;> rcases D with ⟨⟨⟩,⟨⟩⟩ <;> dsimp only [ε,Z15] <;> [
     exact w J.1.1 J.2 d e;exact w h2.1.1 h2.2 d e;
     exact w h4.1.1 h4.2 d e;exact w T.1.1 T.2 d e;
     exact w h5.1.1 h5.2 d e;exact absurd d (by decide);
     exact w S.1.1 S.2 d e;exact absurd d (by decide);
     exact w Z.1.1 Z.2 d e;exact w h3.1.1 h3.2 d e;
     exact absurd d (by decide);exact absurd d (by decide);
     exact w h6.1.1 h6.2 d e;exact absurd d (by decide);
     exact absurd d (by decide);exact absurd d (by decide)]
 have Y:0 < r.sq_lo:=(by rw [hsq];exact sqrt_pos.mpr H);have Q:=Z16 h1 hlo H Y hsq_le h8 hw_le J.1.2 L;have hHall:=global_flow_hall_reduction4 hm h1 hN hWN I y hW65 i.hE_sub i.hE_card
   (c₁:=i.c₁) (c₂:=i.c₂) (c₃:=i.c₃) (c₄:=i.c₄)
   (by have:=i.hc₁_safe;omega)
   (by have:=i.h00_lo;have:=i.h00_hi;omega)
   (by have:=i.h10_lo;have:=i.h10_hi;omega)
   (by have:=i.h11_lo;have:=i.h11_hi;omega)
   i.hc₁_safe
   (i.hV_strip_card (false,true)) i.hVsafe_card
   (i.hV_strip_card (false,false)) (i.hV_strip_card (true,false)) (i.hV_strip_card (true,true))
   i.σ i.hV_safe ε hε_bounds U Q
 exact grid_labeling_of_hall i.σ hHall⟩
open Classical in
lemma Z17 (r:Z0x) (u:Z11 r=true)
   {m n:ℕ} (hm:3<=m) (h1:m<=n) (hlo:r.N_lo<=m*n) (hhi:m*n<=r.N_hi) : ∃ f:Fin m × Fin n ≃ Fin (m*n),
     ∀ p q:Fin m × Fin n,gridAdj m n p q->Nat.Coprime ((f p:ℕ)+1) ((f q:ℕ)+1) := @Z17_box.down r u m n hm h1 hlo hhi
def Z18:ℕ->ℕ->List kb->List kb
 | 0,_,a=>a
 | f+1,n,a =>
   if n=0 then a else
   let v:=(n/16) % 16
   match n % 16 with
   | 1=>Z18 f (n/256) (.s (.x v) .n :: a)
   | 2=>Z18 f (n/256) (.a (.x v) :: a)
   | 3=>Z18 f (n/256) (.s (.c v) .n :: a)
   | 4=>Z18 f (n/256) (.a (.c v) :: a)
   | 5=>Z18 f (n/68719476736) (.s (.y v ((n/256) % 268435456)) .n :: a)
   | 6=>Z18 f (n/68719476736) (.a (.y v ((n/256) % 268435456)) :: a)
   | _=>a
def dK (n:ℕ):List kb:=Z18 50 n []
end
private def r1 : Z0x := ⟨25000, 158, 447, 28500, 655, 111, 109, 76, 119, 117, 2, 3, [130000000, 132000000, 134000000, 140000000, 154000000, 156000000, 158000000, 162000000, 168000000, 170000000, 172000000, 176000000, 188000000, 190000000], [(68670821,dK 0x33440474e948616706954c166de1258166c33403066aefccf066a03c5f06695b5780668e50c0066892e3906685a454066833760066818f4c066806e660667fa9ed0667f24770667ec9e10667e8c6d0667e62c10667e46800667e33590611111111111111111111111121211222323242),(38401866,dK 0x730304729f69f166dc804416111111213122223242424242424242),(40766031,dK 0x63b4046e07a481665bc2b0061121211212223242424242424242),(84953062,dK 0x1304747acab16705fb9b166e5af3e166d6a0f7166cda2ce066c79701066c38f65066c0e3cd066bf2090066bdf774066bd3427066bcb3eb066bc5fc7066bc2899066bc046c066bbecb5066bbdd2a06111111111111111111111111212112123242),(25810773,dK 0x9383530324740fef3166bea5321611112112224252),(12579069,dK 0xc353a4046852a67162112324252525252),(25810773,dK 0x938353032474e6425166d34ad91668512a00611112122325252),(11313096,dK 0xd37303046d7043b161121224252525252),(25810773,dK 0x9383530324733678f166a9f7ee1611112112324252)]⟩
private def r2 : Z0x := ⟨28500, 168, 477, 32000, 653, 112, 111, 78, 120, 119, 2, 3, [130000000, 132000000, 138000000, 140000000, 148000000, 150000000, 154000000, 160000000, 162000000, 170000000, 172000000, 188000000, 190000000], [(53006313,dK 0x43031476cd3211671e0e36166ee561e166cab79d066aea8b7066997d100668a06700667efeb506677424706671e5ad0666e36230666bb13206669fa0e06668cfd40666805a9066677cc706667202c06666e18f06666b73d066669aa4061111111111111111111111212112122232324242),(36640181,dK 0x83030470ffe5b166a28a2e0611112112223242424242424242),(38882326,dK 0x7303046bf8bba061111211212223242424242424242),(65467756,dK 0x331475faec6167152fe1166ee66f4166d64726066c54aca066b99ffc066b1bf00066ac7c7f066a90077066a6b482066a53245066a4351a066a38f66066a3230b066a2dc3c066a2adfa066a28fc5066a27c0b0611111111111111111111111111212112122242),(24148231,dK 0xa3937303046f9a5011667be5e606112112324252),(12090983,dK 0xb343246a94549162112325252525252),(24148231,dK 0xa393730304706f15316686a55e06112112224252),(10886021,dK 0xc36354785cbc516111112325252525252),(24148231,dK 0xa3937303046ec25341666c2edc16112112324252)]⟩
private def r3 : Z0x := ⟨32000, 178, 505, 46000, 632, 116, 112, 79, 124, 120, 2, 3, [130000000, 132000000, 134000000, 138000000, 144000000, 148000000, 150000000, 152000000, 160000000, 162000000, 164000000, 166000000, 172000000, 174000000, 188000000, 190000000], [(46699327,dK 0x730304743c831166f28970066ae35030667a74d2066563e9e0611111121211222223242424242424242),(34230256,dK 0x9303046f967281611112112223242424242424242),(36335127,dK 0x83d40469e0f5406112112122232424242424242),(47423829,dK 0x63b404751d7f816710959d166ea4a8c066cd9f3c066b90c0f066aab901066a0f55e0669a65e206696085506693257a066913f120668fffc10668f2e840668ea5930668e4c050668e117c0668deb3d0668dd2410611111111111111111111111121213112223242),(21013804,dK 0xc3a32334741a37616695081e16112112324252),(11724918,dK 0xe3430464328990621224252525252),(21013804,dK 0xc3a3233474fd50f166a2149f06112112324252),(10558088,dK 0xf353146b2b0030611123252525252),(21013804,dK 0xc3a3233473339781667fd2aa16112112325252)]⟩
private def r4 : Z0x := ⟨46000, 214, 606, 75000, 608, 122, 116, 83, 130, 124, 2, 4, [130000000, 134000000, 138000000, 154000000, 160000000, 162000000, 164000000, 174000000, 176000000, 188000000, 190000000], [(42039631,dK 0x33030470aa54a0666b9213061111211222223242424242424242),(30867040,dK 0x53030469a7ee30611211222424242424242),(32834635,dK 0x43547bc0b9a1664e50d40611121232424242424242),(29013838,dK 0x6303047273e44166ab800f0665531da0611112112122242424252525252),(15362685,dK 0x83735303046b925ad1611211232525252),(11137690,dK 0x9313045f9053b0612224252525252),(15362685,dK 0x83735303046bb5c740611211232525252),(10024244,dK 0xa323041121224252525252),(15362685,dK 0x83735303046aadb9a1611212232525252)]⟩
private def r5 : Z0x := ⟨75000, 273, 774, 140000, 583, 129, 122, 89, 137, 130, 2, 4, [130000000, 152000000, 154000000, 162000000, 170000000, 178000000, 180000000, 182000000, 184000000, 202000000, 204000000], [(37029124,dK 0x1303046a6acd906111112123232424242424242),(27183516,dK 0x430304639915406111222424242424242),(29036717,dK 0x332471e61ac0611021232424242424242),(24964249,dK 0x5303046a071ee061121122242425252525252),(21311232,dK 0x635323030464164a40611123252),(12907002,dK 0x9383037a59e01161112325252),(21311232,dK 0x635323030464164a40611123252),(12594322,dK 0xa39373037a31d12161112325252),(21311232,dK 0x635323030464164a40611123252)]⟩
private def r6 : Z0x := ⟨140000, 374, 1058, 300000, 552, 138, 129, 96, 146, 137, 2, 4, [], [(52922422,dK 0xaf25cea35af1ce0135af0122b35aeaba2d35adaa1fb35aad4bc335a28ec6c25911a1d61578d321415609e2890568ad8430611122232),(27229274,dK 0xc56949a45c54e54a45c4c615745c23a7be45b87ee3b359e07c0d2578db45d157949fb016112122324242),(27351295,dK 0xc543a4145c53115545c4d452245c315cb145bbf45b545a692a3d2581f663e1583ac1ce1660f31bf062112324242),(31713563,dK 0xc07561545c066ccd45c0294e145bf2bb4645bb6dcb345af2d1d53594b00321573a229b0578c8c03160121123242),(37845143,dK 0xaf2641345af1d78545aefdb3c45ae82a0435ac88fbc35a59c4293593c79a62577ec13b157af1bcb1601123252),(17658213,dK 0xc542de855c528d2855c492ef255c17aff655b2a93b5458e7d607258b6f16b265fe8afd06123252),(41742203,dK 0xaf254de35af17ffb35aee3b9c35ae19d6635ab3e11235a2946a9258edb2a3257318d811575acbac1611124252),(20457081,dK 0xc56ab7655c55717f55c4f3ff755c2ecfdf45b8b0ba0459a25e2525708bf9305685db3a06213252),(32971909,dK 0xaf24c9f45af149cc45aed1bb245adc46ae45a9ef0a8459dc42803585e90a1256aa5268056d9a67c1611124252)]⟩
private def r7 : Z0x := ⟨300000, 547, 1549, 1000000, 507, 152, 138, 105, 160, 146, 2, 4, [], [(47019633,dK 0xb28d41135b285b3535b26b14235b20dfd435b0d12e335acf560c35a17e21e2589a5905156b506dd056f566370611022232),(25071018,dK 0xc79217b55c77e8c745c71220c45c4d46a645bb48d94459f63016257672cdc057227d94061112324242),(25132029,dK 0xc77d6c845c75d01645c6ac0cd45c32bc8345b57af18359474dcc156ae1f340567652cb061112324242),(27755491,dK 0xc43742545c422fe745c3bfc9b45c1ed14a45baad31045a48637b257f0cdf0155cb8737050121224252),(33376105,dK 0xb28b8f545b27bad945b23a47045b133ada45ad0502d359fc03b3358412aed15638a7aa0561e7f9306022252),(16071933,dK 0xc77cbe355c7525da55c64702055c07dcdd45a8575a3357bc95b01571714ea1611225252),(37372310,dK 0xb28c8dc35b27ff1235b2482a135b15646935ad8ee6035a1640312586ae33815653421105629f9a106022252),(18687770,dK 0xc7917d055c77a69e55c6fa4ac55c46372555b754f244593538a52565a71560501124252),(29029091,dK 0xb28b40645b27787445b21a66c45b073dc245aa164b5359776c1a257860d821577f28e41611123252)]⟩
private def r8 : Z0x := ⟨1000000, 1000, 2828, 2100000, 486, 161, 152, 119, 169, 160, 3, 5, [], [(45097794,dK 0xb39c57235b38ee8135b35daa835b2abd8235b04a40335a896e0f2595a9aac1578178c9055aebeb1050111123242),(24064341,dK 0xc87069555c85e9b755c81154855c672fdf45bed1c4a45a5d7473257bcf86d157636bd8061112324242),(24087220,dK 0xc86a51155c855fad55c7fe41155c6248cb45bdaec6245a30b7b42578ffd6f0573108b206111232424242),(25559104,dK 0xc69fe9a45c68813445c60820a45c37da1f45b91e387359c2007c2571f99dd056cddad60611123242),(31995737,dK 0xb39cf8745b38feab45b357c9e45b26bc8c45ae994ea35a1a370e3585564381562e9c71055fca5e406022252),(15446574,dK 0xc869b6155c845ef755c75915055c20b58155aa8b3c0357cb1ee715707da870611225252),(35961436,dK 0xb39bd5735b388a7f35b330caf35b1aab3135abb827c3599d178d2579d9bc915789577c1611124252),(18009024,dK 0xc86fa0f55c85349755c7b073555c44e99445b419b08358b68500155d8e9d30511224252),(27801249,dK 0xb39cd2045b38d0da45b33f31245b1cbb9445abd577c45998bc6a25795539d1577b83c21601123252)]⟩
private def r9 : Z0x := ⟨2100000, 1449, 4098, 4000000, 469, 168, 161, 128, 176, 169, 3, 5, [], [(43442878,dK 0xb4c4ad435b4ba1be35b491c4935b3f9afb35b1d612335aade8002598d1a93257ae9fbe155bff4ea050102123242),(23339839,dK 0xc91ba9455c9059db55c8a301655c6ad30545bd95bc245a13da0325752addf056d40630061112324252),(23347465,dK 0xc9198f055c905e3b55c8ae0c055c6f779c45bed03f745a45dd932579912af05726b377061112324242),(24514296,dK 0xc7db99f45c7b9aaa45c6fba6a45c3270a545b4061fd358faeeee156465db9055fe98330621224252),(30745018,dK 0xb4c458745b4b669c45b477f7745b3671f445aef8b2235a040bb925817521c155ea45f80501023252),(15027126,dK 0xc916bd055c8e48f955c791d9c55bfd895745a25aac435733c821156577a8906023252),(34756474,dK 0xb4c3bb435b4b201935b45dc0935b2d971d35acb7c45359a0af2525790175a1576b9b2516111242),(17528565,dK 0xc91a13a55c8f33e755c80f40455c314cda45ad44f08357f9758315720f6c806112252),(26710683,dK 0xb4c39e645b4afd1d45b44a12145b256a8645aa6add83593a226f2571bb3b6156f0f5651611124252)]⟩
private def r10 : Z0x := ⟨4000000, 2000, 5656, 16777216, 429, 184, 168, 135, 192, 176, 3, 5, [], [(40743153,dK 0xb6c676d35b6b962635b68413135b5ae80235b28d9e835a83d221258f7c524156c8d78a056b8bfc10611123242),(22783116,dK 0xc98119d55c970c7655c925a9055c7cde6745c0fb0f745a93f312257df77a3157675750061112324252),(22790743,dK 0xc97ef1555c96b08255c90fc9d55c75798545bf0136b45a3cbec12577bc08d056f0a6ae061112324242),(23614387,dK 0xc89a8a255c88a8c455c843f5e55c6cbdcf45bfa6de245a772a25257cd5b3f157612afd0611123252),(28754542,dK 0xb6c690345b6b79a245b66fc8545b52168a45afaa679359daa402257ba835c157848aac1611124252),(14783083,dK 0xc97e8f455c95d2b955c874bce55c2ff3fe55aa8b6c9357b4f8ca156d3e8920621225252),(32537208,dK 0xb6c569045b6b345045b66660f45b529fb445afc490a359e2a619257c6be7915795f0851611124252),(17254017,dK 0xc97e5ba55c95814055c87374955c37abba45ad80501357f69b4815715271206112252),(24979502,dK 0xb6c5af445b6af96745b63612045b3bede745a991395358e9d7c5256affc030566431af06022242)]⟩
private def r11 : Z0x := ⟨16777216, 4096, 11585, 4294967296, 320, 248, 185, 152, 256, 193, 4, 7, [], [(33566764,dK 0xbaf852935bae9c9535baa1f3935b9482fc35b380d9435a094f02257edf752155b9683c050102224242),(22691600,dK 0xc90c8eb55c8f5d8055c88d9cd55c65f09d45ba79dbb3597bfe412568fde78056020dfe0602224252),(22691600,dK 0xc90c8eb55c8f763a55c89640555c691ed945bb6bf613599a060a256ae29c405619ef480602224252),(23088170,dK 0xc89d36755c88a93e55c83695555c664c8245bc37d44359c02d1f256dc100d0564315260621224252),(25086270,dK 0xbaf6d4145bade5d245ba5882445b7a77e245ac55446358efbe0f2567ab49b0560c7fa106022252),(15050004,dK 0xc909e1a55c8d763b55c7833bf55bfbb2af45a21ed403572ed7001564f91950602325252),(28380851,dK 0xbaf7afb45bae640145ba9188245b90445045b2505bc359ca2e542577614651570bc14906112242),(17559071,dK 0xc90c42455c8ed23955c83622855c459cc145b21c8de3586bfd0f157a1b24a1611225252),(21791691,dK 0xbaf5b5c45bad272f45b9f61eb45b523ac245a29e531357e467a4157894a301601123252)]⟩
private def r12 : Z0x := ⟨4294967296, 65536, 185363, 17592186044416, 232, 344, 249, 216, 352, 257, 5, 9, [], [(14988994,dK 0xbe2adb655bdfd35455bccb42955b492ccd4597980e4357058686156c114951611124242525252),(13662010,dK 0xc0623bc559d0b0fc356e0681c1564f46550621224252525252),(14325502,dK 0xbf3f26e5599b5112356b6a8661562a3dfe0621224252525252),(11702040,dK 0xc424db055aa40b9e457b81b4625701e0c71611224252525252),(14333128,dK 0xbe2c77055be0856b55bd0976355b5cc1364599a23ac3570af2c71569bdadc1621224252),(9383632,dK 0xc883d1a55c81e08055c4200f255ab12a32457b63d3e156d8898f16212242525252),(14333128,dK 0xbe2c77055be0856b55bd0976355b5cc1364599a23ac3570af2c71569bdadc1621224252),(9383632,dK 0xc883d1a55c81e02b55c41fcc555ab113cb457b61735156d85c5b162122425252),(14333128,dK 0xbe2c77055be0856b55bd0976355b5cc1364599a23ac3570af2c71569bdadc1621224252)]⟩
private def r13 : Z0x := ⟨17592186044416, 4194304, 11863283, 1152921504606846976, 169, 472, 345, 312, 480, 353, 7, 12, [], [(11663907,dK 0xbf199ae55becffe455bc6f5de55af0203d458ba6d54356651b3f05635ca090621224252525252),(11290217,dK 0xbfe123455a017ed94571c3c0815690c2b71611224252525252),(11290217,dK 0xbfe123455a017eef4571c3c3e15690c3111611224252525252),(11252085,dK 0xbff5ea455a0598024572027f3156937d911611224252525252),(11290217,dK 0xbf1bc5655bee358e55bcfa57755b13e821558e75a5235677cbb20561ec9a10621225252),(8285438,dK 0xc6a532e55c61f92955c0817ce55a35532f45746498d15697148216212252525252),(11290217,dK 0xbf1bc5655bee358e55bcfa57755b13e821558e75a5235677cbb20561ec9a10621225252),(8285438,dK 0xc6a532e55c61f91755c08171055a35509d4574646bd15697125316212252525252),(11290217,dK 0xbf1bc5655bee358e55bcfa57755b13e821558e75a5235677cbb20561ec9a10621225252)]⟩
private def r14 : Z0x := ⟨1152921504606846976, 1073741824, 3037000499, 18889465931478580854784, 136, 584, 473, 440, 592, 481, 8, 14, [], [(11297843,dK 0xbfa063355bf4c04255bc8684b55ad0957b458797a392582aca5a265e6c3e20621224252525252),(11008042,dK 0xc03ffe155a42324645769178a156cd541d1611224252525252),(11008042,dK 0xc03ffe155a42324b457691792156cd54241611224252525252),(11008042,dK 0xc03ffe155a42324e457691796156cd54281611224252525252),(11008042,dK 0xbfa174955bf54bb355bcbadb255adafa344587e15d625812a705260102325252),(8575239,dK 0xc5b51b655c5496c855c0cbc6855a78d158457a2dd32256e8f1af16112242525252),(11008042,dK 0xbfa174955bf54bb355bcbadb255adafa344587e15d625812a705260102325252),(8575239,dK 0xc5b51b655c5496b655c0cbbac55a78ce63457a2da63256e8ef4e16112242525252),(11008042,dK 0xbfa174955bf54bb355bcbadb255adafa344587e15d625812a705260102325252)]⟩
private def r15 : Z0x := ⟨18889465931478580854784, 137438953472, 388736063996, 19342813113834066795298816, 120, 664, 585, 552, 672, 593, 9, 16, [], [(11366481,dK 0xbf6875455bf2f0de55bd44dec55b1a4283558f7448535692515f1565a93e00611224252525252),(11114811,dK 0xbff1caa55a6380134579e91a2157023c861611124252525252),(11114811,dK 0xbff1caa55a6380174579e91a8157023c8c1611124252525252),(11114811,dK 0xbff1caa55a6380144579e91a4157023c881611124252525252),(11114811,dK 0xbf664cf55bf17edd55bc79b5a55ad797354587f5f212581c1f45260121325252),(8910798,dK 0xc4c2d7555c4583c655c0110ef55a819839457b8e75625708653716112242525252),(11114811,dK 0xbf664cf55bf17edd55bc79b5a55ad797354587f5f212581c1f45260121325252),(8910798,dK 0xc4c2d7555c4583bb55c01107f55a81966b457b8e5862570863911611224252525252),(11114811,dK 0xbf664cf55bf17edd55bc79b5a55ad797354587f5f212581c1f45260121325252)]⟩
private noncomputable def r1_ok_box : PLift (Z11 r1 = true) := ⟨by decide +kernel⟩
private lemma r1_ok : Z11 r1 = true := r1_ok_box.down
private noncomputable def r2_ok_box : PLift (Z11 r2 = true) := ⟨by decide +kernel⟩
private lemma r2_ok : Z11 r2 = true := r2_ok_box.down
private noncomputable def r3_ok_box : PLift (Z11 r3 = true) := ⟨by decide +kernel⟩
private lemma r3_ok : Z11 r3 = true := r3_ok_box.down
private noncomputable def r4_ok_box : PLift (Z11 r4 = true) := ⟨by decide +kernel⟩
private lemma r4_ok : Z11 r4 = true := r4_ok_box.down
private noncomputable def r5_ok_box : PLift (Z11 r5 = true) := ⟨by decide +kernel⟩
private lemma r5_ok : Z11 r5 = true := r5_ok_box.down
private noncomputable def r6_ok_box : PLift (Z11 r6 = true) := ⟨by decide +kernel⟩
private lemma r6_ok : Z11 r6 = true := r6_ok_box.down
private noncomputable def r7_ok_box : PLift (Z11 r7 = true) := ⟨by decide +kernel⟩
private lemma r7_ok : Z11 r7 = true := r7_ok_box.down
private noncomputable def r8_ok_box : PLift (Z11 r8 = true) := ⟨by decide +kernel⟩
private lemma r8_ok : Z11 r8 = true := r8_ok_box.down
private noncomputable def r9_ok_box : PLift (Z11 r9 = true) := ⟨by decide +kernel⟩
private lemma r9_ok : Z11 r9 = true := r9_ok_box.down
private noncomputable def r10_ok_box : PLift (Z11 r10 = true) := ⟨by decide +kernel⟩
private lemma r10_ok : Z11 r10 = true := r10_ok_box.down
private noncomputable def r11_ok_box : PLift (Z11 r11 = true) := ⟨by decide +kernel⟩
private lemma r11_ok : Z11 r11 = true := r11_ok_box.down
private noncomputable def r12_ok_box : PLift (Z11 r12 = true) := ⟨by decide +kernel⟩
private lemma r12_ok : Z11 r12 = true := r12_ok_box.down
private noncomputable def r13_ok_box : PLift (Z11 r13 = true) := ⟨by decide +kernel⟩
private lemma r13_ok : Z11 r13 = true := r13_ok_box.down
private noncomputable def r14_ok_box : PLift (Z11 r14 = true) := ⟨by decide +kernel⟩
private lemma r14_ok : Z11 r14 = true := r14_ok_box.down
private noncomputable def r15_ok_box : PLift (Z11 r15 = true) := ⟨by decide +kernel⟩
private lemma r15_ok : Z11 r15 = true := r15_ok_box.down

theorem tier3_main {m n : ℕ} (hm : 3 <= m) (hmn : m <= n)
    (hlo : 25000 <= m * n) (hhi : m * n <= 19342813113834066795298816) :
    ∃ f : Fin m × Fin n ≃ Fin (m * n),
      ∀ p q : Fin m × Fin n, gridAdj m n p q -> Nat.Coprime ((f p : ℕ) + 1) ((f q : ℕ) + 1) := by
  by_cases h1 : m * n <= 28500; · exact Z17 r1 r1_ok hm hmn hlo h1
  by_cases h2 : m * n <= 32000; · exact Z17 r2 r2_ok hm hmn (by change 28500 <= m * n; omega) h2
  by_cases h3 : m * n <= 46000; · exact Z17 r3 r3_ok hm hmn (by change 32000 <= m * n; omega) h3
  by_cases h4 : m * n <= 75000; · exact Z17 r4 r4_ok hm hmn (by change 46000 <= m * n; omega) h4
  by_cases h5 : m * n <= 140000; · exact Z17 r5 r5_ok hm hmn (by change 75000 <= m * n; omega) h5
  by_cases h6 : m * n <= 300000; · exact Z17 r6 r6_ok hm hmn (by change 140000 <= m * n; omega) h6
  by_cases h7 : m * n <= 1000000; · exact Z17 r7 r7_ok hm hmn (by change 300000 <= m * n; omega) h7
  by_cases h8 : m * n <= 2100000; · exact Z17 r8 r8_ok hm hmn (by change 1000000 <= m * n; omega) h8
  by_cases h9 : m * n <= 4000000; · exact Z17 r9 r9_ok hm hmn (by change 2100000 <= m * n; omega) h9
  by_cases h10 : m * n <= 16777216; · exact Z17 r10 r10_ok hm hmn (by change 4000000 <= m * n; omega) h10
  by_cases h11 : m * n <= 4294967296; · exact Z17 r11 r11_ok hm hmn (by change 16777216 <= m * n; omega) h11
  by_cases h12 : m * n <= 17592186044416; · exact Z17 r12 r12_ok hm hmn (by change 4294967296 <= m * n; omega) h12
  by_cases h13 : m * n <= 1152921504606846976; · exact Z17 r13 r13_ok hm hmn (by change 17592186044416 <= m * n; omega) h13
  by_cases h14 : m * n <= 18889465931478580854784; · exact Z17 r14 r14_ok hm hmn (by change 1152921504606846976 <= m * n; omega) h14
  exact Z17 r15 r15_ok hm hmn (by change 18889465931478580854784 <= m * n; omega) hhi

end Tier3

namespace GridPrimeT2
open Sh OMA.S_grid_prime_labeling
open scoped Classical BigOperators
open Finset Real
open Finset (induction_on)
open Nat (Coprime ModEq cast_ite cast_nonneg cast_one cast_prod cast_sub cast_sum cast_zero chineseRemainder descFactorial_pos descFactorial_succ div_add_mod div_mul_le_self dvd_mod_iff dvd_of_mem_primeFactors dvd_of_mod_eq_zero factorial_mul_descFactorial factorial_pos factorial_succ floor le_of_dvd lt_floor_add_one mem_primeFactors mem_primesLE mod_eq_of_lt mod_lt mod_two_eq_zero_or_one primeCounting prime_dvd_prime_iff_eq prime_of_mem_primeFactors prime_two primesLE primesLE_card_eq_primeCounting sub_add_cancel zero_le)
noncomputable section
private abbrev N:=ℕ
abbrev FN:=Finset ℕ
abbrev Vs:=V_set
abbrev Us:=U_set
abbrev gN:=gridNeighbors
abbrev UF {α} [Fintype α] (p:α->Prop) [DecidablePred p]:=univ.filter p
abbrev eL:=evenLabels
abbrev oL:=oddLabels
abbrev Co:=Coprime
abbrev Pm (m n:ℕ):=Fin m × Fin n
lemma cN (x:ℕ):(0:R)<=(x:R):=cast_nonneg x
abbrev pF (x:ℕ):Finset ℕ:=x.primeFactors.filter (11<=·)
lemma nR {a b:ℕ} (h:a<=b):(a:R)<=(b:R):=by exact_mod_cast h
lemma nP {a:ℕ} (h:0<a):(0:R)<(a:R):=by exact_mod_cast h
lemma yG {a:ℕ} (h:10^25<=a):(10^25:R)<=(a:R):=by exact_mod_cast h
lemma xT {m n:ℕ} (H:m<=n) (D:10^25<=m*n):(m:R)<=((m*n:ℕ):R)/10^12:=by
 have G:=yG D;have F:(m:R)^2<=((m*n:ℕ):R):=by rw[sq];exact_mod_cast (by nlinarith only[H]:m*m<=m*n)
 have E:(10^12*(m:R))^2<=((m*n:ℕ):R)^2:=by rw[show (10^12*(m:R))^2=10^24*(m:R)^2 by ring];nlinarith only[F,G]
 linarith only[le_of_sq_le_sq E (by positivity)]
lemma pq {p q:ℕ} (hp:p.Prime) (hq:q.Prime):p∣q<->p=q:=prime_dvd_prime_iff_eq hp hq
lemma c4 {m n:ℕ} (u:Pm m n):(gN m n u).card<=4:=card_gridNeighbors_le_four u
lemma dR {a b c:R} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
lemma dL {a b c:R} (hc:0<=c) (hb:0<b) (h:b<=a):c/a<=c/b:=div_le_div_of_nonneg_left hc hb h
lemma pL {a b:R} (ha:0<=a) (h:a<=b) (n:ℕ):a^n<=b^n:=pow_le_pow_left₀ ha h n
lemma gL {a b:R} (ha:0<a) (h:a<=b):log a<=log b:=log_le_log ha h
lemma mM {a b c d:R} (h1:a<=b) (h2:c<=d) (hc:0<=c) (hb:0<=b):a*c<=b*d:=mul_le_mul h1 h2 hc hb
lemma lD {a b c:R} (hc:0<c):a<=b/c<->a*c<=b:=le_div_iff₀ hc
lemma dV {a b c:R} (hc:0<c):a/c<=b<->a<=b*c:=div_le_iff₀ hc
lemma pM {p x:ℕ} (h:p∈x.primeFactors):p.Prime:=prime_of_mem_primeFactors h
lemma mE {N x:ℕ}:x∈eL N<->1<=x/\x<=N/\x%2=0:=mem_evenLabels_iff
lemma mO {N x:ℕ}:x∈oL N<->1<=x/\x<=N/\x%2=1:=mem_oddLabels_iff
abbrev dF:=Nat.descFactorial
lemma wA (n:ℕ):dF n 0=1:=Nat.descFactorial_zero n
lemma wB (n:ℕ):dF n 1=n:=Nat.descFactorial_one n
lemma wC (n k:ℕ):dF (n+1) (k+1)=(n+1)*dF n k:=Nat.succ_descFactorial_succ n k
abbrev fc:=Nat.factorial
lemma yM (n:ℕ):0<fc n:=factorial_pos n
lemma xH (n:ℕ):fc (n+1)=(n+1)*fc n:=factorial_succ n
lemma zX (n k:ℕ):dF n (k+1)=(n-k)*dF n k:=descFactorial_succ n k
lemma xI {k n:ℕ} (h:k<=n):0<dF n k:=descFactorial_pos.mpr h
lemma xU {k n:ℕ} (h:k<=n):fc (n-k)*dF n k=fc n:=factorial_mul_descFactorial h
abbrev pC {α:Type*} [DecidableEq α] (s:Finset α) (n:ℕ):=s.powersetCard n
abbrev mP:=@Finset.mem_powersetCard
lemma xV {α:Type*} [DecidableEq α] (s:Finset α) (k:ℕ):(pC s k).card=s.card.choose k:=card_powersetCard k s
abbrev cS:=@Finset.card_sdiff_of_subset
abbrev yU:=@Finset.card_union_of_disjoint
abbrev z_:=@Finset.nonempty_iff_ne_empty
abbrev yN:=@Finset.notMem_empty
abbrev zD:=@lt_of_lt_of_le
abbrev sL:=@Finset.sum_le_sum
abbrev zY:=@Finset.sum_le_sum_of_subset_of_nonneg
lemma wc {a b:ℕ} (h:a=b):(a:R)=(b:R):=by exact_mod_cast h
abbrev zO:=@Subtype.ext
abbrev yH:=@Finset.card_erase_of_mem
abbrev mU:=@Finset.mem_union
abbrev mI:=@Finset.mem_insert
abbrev yA:=@sub_nonneg
abbrev yB:=@abs_le
abbrev fK:=@Fintype.card_coe
abbrev sD:=@Finset.sdiff_subset
abbrev sU:=@Finset.subset_univ
abbrev zW:=@Finset.inter_subset_right
abbrev zR:=@mul_nonneg
abbrev xJ:=@div_nonneg
abbrev zS:=@mul_pos
abbrev yV:=@div_pos
abbrev zK:=@exp_pos
abbrev yC:=@pow_pos
abbrev zZ:=@sqrt_pos
abbrev yD:=@add_one_le_exp
abbrev zU:=@Finset.sum_sub_distrib
abbrev xK:=@Finset.sum_add_distrib
abbrev yE:=@Finset.sum_comm
abbrev zF:=@Finset.mul_sum
abbrev yW:=@Finset.sum_mul
abbrev yZ:=@Finset.prod_div_distrib
abbrev yi:=@Finset.prod_one_add
abbrev yo:=@Finset.prod_le_prod
abbrev yI:=@Finset.card_filter
abbrev yF:=@Finset.card_biUnion
abbrev yJ:=@Finset.card_union_le
abbrev yX:=@Finset.card_univ
abbrev xW:=@Finset.card_insert_of_notMem
abbrev yK:=@div_le_div_iff₀
abbrev y_:=@div_lt_iff₀
abbrev wD:=@lt_div_iff₀
abbrev yO:=@inv_anti₀
abbrev zi:=@pow_nonneg
abbrev x8:=@sq_nonneg
abbrev yP:=@Finset.card_pos
abbrev xL:=@Nat.cast_prod
abbrev sI:=@Finset.sum_ite_eq'
abbrev yQ:=@Finset.mem_sigma
abbrev zo:=@Finset.mem_erase
abbrev xX:=@Finset.erase_subset
abbrev yR:=@Finset.insert_erase
abbrev xA:=@Finset.notMem_erase
abbrev zP:=@DecidableEq
lemma wE {ι:Type*} {s:Finset ι} {f:ι->R} (h:∀ x∈s,0<=f x):0<=∑ x∈s,f x:=sum_nonneg h
lemma xY {a:R} (ha:0<=a) {k:ℕ} (hk:0<k):a^k/(fc k:R)<=(exp 1*a/(k:R))^k:=by{have c:=z (pow_div_factorial_le_exp (k:R) (cN k) k) (pow_nonneg (div_nonneg ha (nP hk).le) k);have E:exp (k:R)=(exp 1)^k:=by{rw[← mul_one (k:R),exp_nat_mul]};rw[E,← mul_pow] at c;have D:(0:R)<k:=nP hk;exact (c.trans_eq' (by rw[div_pow];field_simp)).trans_eq (congrArg (·^k) (by ring))}
lemma wF {s:R} {j k:ℕ} (F:0<s) (hj:j<=k) (hk:(k:R)<=s):s^j/(fc j:R)<=s^k/(fc k:R):=by
 induction d:k-j generalizing j with
 | zero=>rw[show j=k by omega]
 | succ d ih=>{have D:j+1<=k:=by{omega};have G:s^j/(fc j:R)<=s^(j+1)/(fc (j+1):R):=by{have H:((j+1:ℕ):R)<=s:=le_trans (nR D) hk;rw[xH,pow_succ];have E:=nP (yM j);push_cast;rw[div_le_div_iff₀ E (by positivity)];linarith only[z (V (by{exact_mod_cast H}:((j:R)+1)<=s) E.le) (pow_nonneg F.le j)]};exact G.trans (ih D (by omega))}
lemma xZ {S:Finset ℕ} (hp:∀ q∈S,q.Prime) (E:∀ q∈S,11<=q):Coprime (∏ q∈S,q) 210:=by
 refine Coprime.prod_left (λ q hq=>?_);have D:=hp q hq;have hk:=E q hq;refine D.coprime_iff_not_dvd.mpr λ H=>?_;have:q∣2*3*5*7:=H;rcases D.dvd_mul.mp this with c | G;{rcases D.dvd_mul.mp c with h2 | F;{rcases D.dvd_mul.mp h2 with I | h3;{have:=(prime_dvd_prime_iff_eq D prime_two).mp I;omega};{have:=(prime_dvd_prime_iff_eq D (by norm_num)).mp h3;omega}};{have:=(prime_dvd_prime_iff_eq D (by norm_num)).mp F;omega}};{have:=(prime_dvd_prime_iff_eq D (by norm_num)).mp G;omega}
def zQ (m:ℕ) {n:ℕ} (p:Pm m n):ℕ:=(p.1.val+p.2.val)*m+p.1.val
lemma xi {m n:ℕ}:Function.Injective (zQ m (n:=n)):=by
 intro p q y;dsimp[zQ] at y;have D:=p.1.isLt;have E:=q.1.isLt;have H:p.1.val+p.2.val=q.1.val+q.2.val :=(by nlinarith);have F:p.1.val=q.1.val :=(by nlinarith);have G:p.2.val=q.2.val :=(by omega);exact Prod.ext (Fin.ext F) (Fin.ext G)
lemma xk {m n:ℕ} {p q:Pm m n} (h:zQ m p<=zQ m q):p.1.val+p.2.val<=q.1.val+q.2.val:=by
 dsimp[zQ] at h;have D:=p.1.isLt;have E:=q.1.isLt;nlinarith
lemma xn {m n:ℕ} {p q:Pm m n} (h:p.1.val+p.2.val < q.1.val+q.2.val):zQ m p < zQ m q:=by
 dsimp[zQ];have D:=p.1.isLt;nlinarith
def yS (m n:ℕ):FN:=(Vs m n).image (zQ m)
lemma xB (m n:ℕ):(yS m n).card=(Vs m n).card:=card_image_of_injective (Vs m n) xi
def xo (m n:ℕ):Vs m n ≃ yS m n :=
 { toFun:=λ v=>⟨zQ m v.1,mem_image_of_mem _ v.2⟩
   invFun:=λ k =>
    let y:=aH.mp k.2
    ⟨y.choose,y.choose_spec.1⟩
   left_inv:=λ v=>by
    dsimp;apply zO;apply xi;exact (aH.mp (mem_image_of_mem (zQ m) v.2)).choose_spec.2
   right_inv:=λ k=>by
    dsimp;apply zO
    exact (aH.mp k.2).choose_spec.2 }
def zI (m n:ℕ):Fin (Vs m n).card ≃ Vs m n:=((yS m n).orderIsoOfFin (xB m n)).toEquiv.trans (xo m n).symm
lemma xp (m n:ℕ) (i:Fin (Vs m n).card):zQ m (zI m n i).1=(((yS m n).orderIsoOfFin (xB m n)) i).1:=by
 have h:=(xo m n).apply_symm_apply
  (((yS m n).orderIsoOfFin (xB m n)) i)
 exact congrArg Subtype.val h
lemma xC {m n:ℕ}:StrictMono (λ i:Fin (Vs m n).card=>zQ m (zI m n i).1):=by
 intro i j y;dsimp;rw[xp,xp];exact ((yS m n).orderIsoOfFin (xB m n)).strictMono y
def zG (m n E D:ℕ):Finset (Pm m n):=(UF (λ i:Fin (Vs m n).card=>E<=i.val/\i.val < D)).image (λ i=>(zI m n i).1)
lemma yL (m n E D:ℕ):zG m n E D⊆Vs m n:=by
 intro v y;simp only[zG,aH] at y;rcases y with ⟨i,_,rfl⟩;exact (zI m n i).2
lemma yY {m n E D:ℕ} (_hlo:E<=D) (F:D<=(Vs m n).card):(zG m n E D).card=D-E:=by
 rw[zG,card_image_of_injective _ (λ a b h=>(zI m n).injective (zO h))];have y:(UF (λ i:Fin (Vs m n).card=>E<=i.val/\i.val < D)).card=(Ico E D).card:=by
  refine card_bij (λ i _=>i.val) (λ i D'=>?_)
   (λ _ _ _ _ h=>Fin.ext h) (λ k hk=>?_)
  {simp only[l,O,true_and,mem_Ico] at D' ⊢;exact D'};{simp only[mem_Ico] at hk;exact ⟨⟨k,zD hk.2 F⟩,by simp[hk],rfl⟩}
 rw[y,Nat.card_Ico]
lemma xM {m n lo₁ hi₁ lo₂ hi₂:ℕ} (h:hi₁<=lo₂):Disjoint (zG m n lo₁ hi₁) (zG m n lo₂ hi₂):=by
 rw[X];intro v w y;simp only[zG,aH,l,O,true_and] at w y;rcases w with ⟨t,⟨_,h1⟩,rfl⟩;rcases y with ⟨u,⟨h2,_⟩,h3⟩;have:=(zI m n).injective (zO h3);subst this;omega
def zC {m n:ℕ} (S:Finset (Pm m n)):Finset (Pm m n):=(Us m n).filter (λ u=>gN m n u⊆S)
lemma xN {m n:ℕ} (E:2<=m) (hn:2<=n) {S₁ S₂:Finset (Pm m n)} (D:Disjoint S₁ S₂) :Disjoint (zC S₁) (zC S₂):=by
 rw[X];intro u w y;have s:=l.mp w;have h2:=l.mp y;obtain ⟨v,t⟩:=gridNeighbors_nonempty E hn s.1;exact X.mp D (s.2 t) (h2.2 t)
lemma xO (m n d:ℕ) (hn:1<=n):(UF (λ p:Pm m n=>p.1.val+p.2.val=d)).card<=m:=by
 have y:UF (λ p:Pm m n=>p.1.val+p.2.val=d) ⊆
  univ.image (λ i:Fin m=>(i,⟨min (d-i.val) (n-1),by omega⟩)):=by
  intro p hp;simp only[l,O,true_and,aH] at hp ⊢;exact ⟨p.1,Prod.ext rfl (Fin.ext (by dsimp;omega))⟩
 exact (C y).trans (card_image_le.trans (by simp))
lemma xq (m n j:ℕ):(UF (λ p:Pm m n=>p.2.val=j)).card<=m:=by
 by_cases hj:j < n
 . have y:UF (λ p:Pm m n=>p.2.val=j) ⊆
    univ.image (λ i:Fin m=>(i,⟨j,hj⟩)):=by
    intro p v;simp only[l,O,true_and,aH] at v ⊢;exact ⟨p.1,Prod.ext rfl (Fin.ext v.symm)⟩
   exact (C y).trans (card_image_le.trans (by simp))
 . have w:UF (λ p:Pm m n=>p.2.val=j)=∅:=by
    ext p;simp only[l,O,true_and,yN,iff_false];have:=p.2.isLt;omega
   rw[w];simp
lemma wG {m n E D:ℕ} (_hn:1<=n) (G:E<=D) (F:D<=(Vs m n).card):(zC (zG m n E D)).card<=(D-E)+m:=by
 let e:=(zC (zG m n E D)).filter (λ u=>u.2.val=0);let f:=(zC (zG m n E D)).filter (λ u=>u.2.val≠0);have i:(zC (zG m n E D)).card=e.card+f.card:=by{rw[← yU (by rw[X];intro u I g;exact (l.mp g).2 (l.mp I).2)];congr 1;ext u;simp only[e,f,mU,l];tauto};have H:e.card<=m:=(C λ u j=>l.mpr ⟨O u,(l.mp j).2⟩).trans (xq m n 0);have h:f.card<=(zG m n E D).card:=card_le_card_of_injOn (λ u=>(u.1,⟨u.2.val-1,by omega⟩)) (λ u j=>let ⟨t,_⟩:=l.mp j;let ⟨k,v⟩:=l.mp t;v ((mem_gridNeighbors k).mpr (Or.inl ⟨rfl,Or.inr (by dsimp;omega)⟩))) (λ w r y s p=>Prod.ext (Prod.mk.inj p).1 (Fin.ext (by have h2:=congrArg Fin.val (Prod.mk.inj p).2;have:=(l.mp r).2;have:=(l.mp s).2;dsimp at h2;omega)));rw[yY G F] at h;omega
lemma wH {m n G F:ℕ} (E:G < F) (D:F<=(Vs m n).card) {v:Pm m n} (J:v∈Vs m n) (I:(zI m n ⟨G,zD E D⟩).1.1.val+(zI m n ⟨G,zD E D⟩).1.2.val < v.1.val+v.2.val) (H:v.1.val+v.2.val < (zI m n ⟨F-1,by omega⟩).1.1.val + (zI m n ⟨F-1,by omega⟩).1.2.val) :v∈zG m n G F:=by
 let y:=(zI m n).symm ⟨v,J⟩;have w:v=(zI m n y).1 :=(by have:=(zI m n).apply_symm_apply ⟨v,J⟩;exact congrArg Subtype.val this.symm);have h1:zQ m (zI m n ⟨G,zD E D⟩).1 < zQ m (zI m n y).1 :=(by rw[← w];exact xn I);have h2:zQ m (zI m n y).1 < zQ m (zI m n ⟨F-1,by omega⟩).1 :=(by rw[← w];exact xn H);have s:G < y.val:=by
  by_contra u
  have:=xC.monotone (show y<=⟨G,zD E D⟩ by
   exact Fin.mk_le_mk.mpr (Nat.not_lt.mp u))
  omega
 have t:y.val < F-1:=by
  by_contra u
  have:=xC.monotone (show ⟨F-1,by omega⟩<=y by
   exact Fin.mk_le_mk.mpr (Nat.not_lt.mp u))
  omega
 simp only[zG,aH,l,O,true_and];exact ⟨y,⟨by omega,by omega⟩,w.symm⟩
lemma xs {m n G E:ℕ} (_hm:2<=m) (hn:2<=n) (I:G<=E) (H:E<=(Vs m n).card):E-G<=(zC (zG m n G E)).card+4*m:=by
 by_cases zd:E-G<=4*m;{omega};have U:G<E:=by{omega};let D:Pm m n->ℕ:=λ v=>v.1.val+v.2.val;let r:=D (zI m n ⟨G,zD U H⟩).1;let p:=(zI m n ⟨E-1,by omega⟩).1;let y:=D p;let t:=(zG m n G E).filter (λ v=>r<D v/\D v+2<y/\v.2.val+1<n);have B:zG m n G E \ t⊆(UF (λ v:Pm m n=>D v=r))∪(UF (λ v:Pm m n=>D v=y))∪(UF (λ v:Pm m n=>D v+2=y))∪(UF (λ v:Pm m n=>v.2.val=n-1)):=λ v c=>by{rcases a7.mp c with ⟨e,F⟩;simp only[t,l] at F;simp only[zG,aH,l,O,true_and] at e;rcases e with ⟨s,⟨h1,h2⟩,rfl⟩;let d:=(zI m n s).1;have Y:r<=D d:=xk (xC.monotone (Fin.mk_le_mk.mpr h1));have z1:D d<=y:=xk (xC.monotone (show s<=⟨E-1,by omega⟩ from Fin.le_def.mpr (Nat.le_sub_one_of_lt h2)));simp only[mU,l,O,true_and];by_cases c1:D d=r <;>[exact Or.inl (Or.inl (Or.inl c1));skip];by_cases c2:D d=y <;>[exact Or.inl (Or.inl (Or.inr c2));skip];by_cases c3:D d+2=y <;>[exact Or.inl (Or.inr c3);skip];by_cases c4:D d+1=y <;>[{exfalso;have P:=(l.mp (zI m n s).2).2;have W:=(l.mp (zI m n ⟨E-1,by omega⟩).2).2;simp[isBlack,Bool.eq_false_iff] at P W;dsimp[D,d,y,p] at P W c4;omega};{right;have S:¬ d.2.val+1<n:=λ hh=>F ⟨aH.mpr ⟨s,l.mpr ⟨O _,h1,h2⟩,rfl⟩,by{dsimp[D,d] at *;omega},by{dsimp[D,d] at *;omega},hh⟩;have:=d.2.isLt;dsimp[d] at *;omega}]};have h4:(zG m n G E \ t).card<=4*m:=by{have h3:(UF (λ v:Pm m n=>D v+2=y)).card<=m:=by{by_cases h2:2<=y <;>[exact (C (λ v c=>l.mpr ⟨O v,Nat.eq_sub_of_add_eq (l.mp c).2⟩)).trans (xO m n (y-2) (by omega));{have j:UF (λ v:Pm m n=>D v+2=y)=∅:=by{ext v;simp only[l,O,true_and,yN,iff_false];omega};rw[j,card_empty];exact zero_le m}]};exact (C B).trans ((yJ _ _).trans ((Nat.add_le_add_right (yJ _ _) _).trans ((Nat.add_le_add_right (Nat.add_le_add_right (yJ _ _) _) _).trans ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (xO m n r (by omega)) (xO m n y (by omega))) h3) (xq m n (n-1))).trans_eq (by ring)))))};have Z:(zG m n G E).card<=t.card+4*m:=by{have J:t⊆zG m n G E:=filter_subset _ _;have hs:=cS J;have:=C J;omega};have z6:t.card<=(zC (zG m n G E)).card:=card_le_card_of_injOn (λ v=>if h:v.2.val+1<n then (v.1,⟨v.2.val+1,h⟩) else v) (λ v c=>by{simp only[mem_coe,t,l] at c;rcases c with ⟨e,ze,zf,S⟩;dsimp;rw[dif_pos S];have P:=(l.mp (yL m n G E e)).2;simp only[isBlack,Bool.eq_false_iff,ne_eq,beq_iff_eq] at P;let u:Pm m n:=(v.1,⟨v.2.val+1,S⟩);have Q:u∈Us m n:=by{simp only[Sh.U_set,isBlack,l,O,true_and,beq_iff_eq,u];omega};refine l.mpr ⟨Q,λ w L=>?_⟩;have o:w.1.val+w.2.val=u.1.val+u.2.val+1\/u.1.val+u.2.val=w.1.val+w.2.val+1:=by{rcases (mem_gridNeighbors Q).mp L with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩ <;> simp only[h1] <;> omega};dsimp[u] at o;exact wH U H (l.mp L).1 (by dsimp[r,D] at *;omega) (by dsimp[y,p,D] at *;omega)}) (λ g M i K j=>by{have zc:g.2.val+1<n:=(l.mp M).2.2.2;have zb:i.2.val+1<n:=(l.mp K).2.2.2;dsimp at j;rw[dif_pos zc,dif_pos zb] at j;exact Prod.ext (Prod.mk.inj j).1 (Fin.ext (Nat.succ.inj (congrArg Fin.val (Prod.mk.inj j).2)))});rw[yY I H] at Z;omega
abbrev zA:Type:=Bool × Bool × Bool
abbrev f3:zA:=(false,false,false)
def zH (x:ℕ):zA:=(decide (3 ∣ x),decide (5 ∣ x),decide (7 ∣ x))
def zB (N:ℕ):ℕ:=N/(30*Nat.log 2 N)
def zE (N:ℕ):FN:=(eL N).filter (λ e=>Nat.Prime (e/2)/\Nat.sqrt N < e/2)
def zJ (N:ℕ):FN:=(oL N).filter (λ y=>y=1\/(Nat.Prime y/\N/8 < y))
lemma wI {x:R} (D:0<=x):log x<=4*sqrt (sqrt x):=by
 by_cases t:x=0;{rw[t,log_zero];positivity};have w:0 < x:=lt_of_le_of_ne D (Ne.symm t);have v:0 < sqrt x:=zZ.mpr w;have u:0 < sqrt (sqrt x):=zZ.mpr v;have r:sqrt (sqrt x)*sqrt (sqrt x)=sqrt x:=mul_self_sqrt v.le;have s:sqrt x*sqrt x=x:=mul_self_sqrt D;have y:log x=4*log (sqrt (sqrt x)):=by
  calc log x=log (sqrt x*sqrt x):=by rw[s]
   _=log (sqrt x)+log (sqrt x):=log_mul v.ne' v.ne'
   _=2*log (sqrt (sqrt x)*sqrt (sqrt x)):=by rw[r];ring
   _=2*(log (sqrt (sqrt x))+log (sqrt (sqrt x))):=by rw[log_mul u.ne' u.ne']
   _=4*log (sqrt (sqrt x)):=by ring
 rw[y];have E:=log_le_sub_one_of_pos u;linarith
lemma zN {N:ℕ} (D:10^25<=N):(57:R)<=log N:=by
 have v:exp 57 < (10^25:R) :=(by have h1:exp 1 < (2.7182818286:R):=exp_one_lt_d9;rw[show (57:R)=((57:ℕ):R)*1 by norm_num,exp_nat_mul];have hp:exp 1^57 < (2.7182818286:R)^57:=pow_lt_pow_left₀ h1 (zK 1).le (by norm_num);exact lt_trans hp (by norm_num));have w:(10^25:R)<=(N:R) :=(by exact_mod_cast D);have y:(0:R) < (N:R):=zD (by norm_num) w;have u:exp 57 < (N:R):=zD v w;exact le_of_lt ((lt_log_iff_exp_lt y).mpr u)
lemma xu {x:R} (D:0<=x):log x<=2*sqrt x:=by
 by_cases v:x=0;{rw[v,log_zero];positivity};have w:0 < x:=lt_of_le_of_ne D (Ne.symm v);have t:0 < sqrt x:=zZ.mpr w;have u:sqrt x*sqrt x=x:=mul_self_sqrt D;have y:log x=2*log (sqrt x):=by
  calc log x=log (sqrt x*sqrt x):=by rw[u]
   _=log (sqrt x)+log (sqrt x):=log_mul t.ne' t.ne'
   _=2*log (sqrt x):=by ring
 rw[y];have E:=log_le_sub_one_of_pos t;linarith
lemma xP {N:ℕ} (D:10^25<=N):sqrt (N:R)*log N<=(N:R)/10^5:=by
 have y:(0:R) < N :=(by exact_mod_cast (zD (by positivity) D));have E:(10^12:R)<=sqrt (N:R):=by{rw[le_sqrt (by norm_num) y.le];have:(10^24:R)<=(N:R) :=(by exact_mod_cast (le_trans (by norm_num) D));linarith};have u:(10^6:R)<=sqrt (sqrt (N:R)) :=(by rw[le_sqrt (by norm_num) (sqrt_nonneg _)];linarith);have F:log N<=4*sqrt (sqrt (N:R)):=wI y.le;have v:sqrt (sqrt (N:R))*sqrt (sqrt (N:R))=sqrt (N:R):=mul_self_sqrt (sqrt_nonneg _);have w:sqrt (N:R)*sqrt (N:R)=(N:R):=mul_self_sqrt y.le
 calc sqrt (N:R)*log N
  <=sqrt (N:R)*(4*sqrt (sqrt (N:R))):=z F (sqrt_nonneg _)
  _<=sqrt (N:R)*(4*(sqrt (N:R)/10^6)):=by
   have:sqrt (sqrt (N:R))*10^6<=sqrt (N:R):=by
    calc sqrt (sqrt (N:R))*10^6
     <=sqrt (sqrt (N:R))*sqrt (sqrt (N:R)):=z u (sqrt_nonneg _)
     _=sqrt (N:R):=v
   gcongr;linarith
  _=(4/10^6)*(sqrt (N:R)*sqrt (N:R)):=by ring
  _=(4/10^6)*(N:R):=by rw[w]
  _<=(N:R)/10^5:=by linarith
lemma yT {N:ℕ} (D:10^25<=N):log N<=(N:R)/10^11:=by
 have y:(0:R) < N :=(by exact_mod_cast (zD (by positivity) D));have u:(10^12:R)<=sqrt (N:R):=by{rw[le_sqrt (by norm_num) y.le];have:(10^24:R)<=(N:R) :=(by exact_mod_cast (le_trans (by norm_num) D));linarith};have E:=xu y.le;have w:sqrt (N:R)*sqrt (N:R)=(N:R):=mul_self_sqrt y.le;have v:sqrt (N:R)<=(N:R)/10^12:=by
  rw[lD (by norm_num)]
  calc sqrt (N:R)*10^12<=sqrt (N:R)*sqrt (N:R) :=z u (sqrt_nonneg _)
   _=(N:R):=w
 calc log N<=2*sqrt (N:R):=E
  _<=2*((N:R)/10^12):=by linarith
  _<=(N:R)/10^11:=by linarith
lemma zV {N:ℕ} (E:10^25<=N):(N:R)/(45*log N)<=(zB N:R)/\(zB N:R)<=(N:R)/(40*log N):=by
 have s:=nP (zD (by positivity) E);have A:=zN E;have h:=log_two_gt_d9;have g:=log_two_lt_d9;have v:((2^Nat.log 2 N:ℕ):R)<=(N:R):=by{exact_mod_cast Nat.pow_log_le_self 2 (by omega:N≠0)};have u:((N:R)<((2^(Nat.log 2 N+1):ℕ):R)):=by{exact_mod_cast Nat.lt_pow_succ_log_self (by omega:1<2) N};have o:(Nat.log 2 N:R)<=log N/log 2:=(lD (by linarith)).mpr (by{rw[← log_pow];exact gL (by positivity) (by push_cast at v;exact v)});have F:log N/log 2-1<(Nat.log 2 N:R):=by{have D:=Real.log_lt_log s (by push_cast at u;exact u);rw[log_pow] at D;push_cast at D;rw[sub_lt_iff_lt_add,y_ (by linarith)];exact D};have e:1<=Nat.log 2 N:=Nat.le_log_of_pow_le (by omega) (by have:2<=N:=le_trans (by norm_num) E;simpa using this);have y:(0:R)<(30*Nat.log 2 N:ℕ):=nP (by omega);have G:(N:R)/((30*Nat.log 2 N:ℕ):R)-1<(zB N:R):=by{rw[sub_lt_iff_lt_add,y_ y];have:=div_add_mod N (30*Nat.log 2 N);have:=mod_lt N (by omega:0<30*Nat.log 2 N);exact_mod_cast (by{dsimp[zB];nlinarith}:N<(zB N+1)*(30*Nat.log 2 N))};have k:(zB N:R)<=(N:R)/((30*Nat.log 2 N:ℕ):R):=(lD y).mpr (by dsimp[zB];exact_mod_cast div_mul_le_self N (30*Nat.log 2 N));have b:((30*Nat.log 2 N:ℕ):R)<=43.3*log N:=by{push_cast;have:=z o (by norm_num:(0:R)<=30);have:=mul_le_mul_of_nonneg_left (dL (by linarith:(0:R)<=log N) (by norm_num) h.le) (by norm_num:(0:R)<=30);have:(30:R)*(log N/0.6931471803)<=43.3*log N:=by{rw[mul_div_assoc',dV (by norm_num)];nlinarith};linarith};have c:40*log N<=((30*Nat.log 2 N:ℕ):R):=by{push_cast;have B:log N/0.6931471808-1<=(Nat.log 2 N:R):=by{have:=dL (by linarith:(0:R)<=log N) (by linarith) g.le;linarith};have S:(40:R)*log N<=30*(log N/0.6931471808-1):=by{have K:0<=(30/0.6931471808-40:R)*log N-30:=by{nlinarith};linarith [show 30*(log N/0.6931471808-1)-40*log N=(30/0.6931471808-40:R)*log N-30 by ring]};linarith};have h1:(N:R)/(43.3*log N)<=(N:R)/((30*Nat.log 2 N:ℕ):R):=by{gcongr};have P:1<=(N:R)/(43.3*log N)-(N:R)/(45*log N):=by{have r:=yT E;rw[show (N:R)/(43.3*log N)-(N:R)/(45*log N)=(1.7*(N:R))/(1948.5*log N) by{field_simp;ring},lD (by positivity)];linarith};exact ⟨by linarith,k.trans (by gcongr)⟩
lemma wJ {N:ℕ} (D:10^25<=N):(3/10:R)*(N:R)/log N<=((zE N).card:R):=by
 have g:=nP (zD (by positivity) D);have T:=zN D;have t:0<log N:=by{linarith};let y:=(primesLE (N/2)).filter (λ p=>Nat.sqrt N<p);let m:R:=((N/2:ℕ):R);have M:y.card<=(zE N).card:=card_le_card_of_injOn (λ p=>2*p) (λ p S=>by{simp only[mem_coe,y,l,mem_primesLE] at S;rcases S with ⟨⟨_,r⟩,e⟩;have:=r.pos;dsimp;refine l.mpr ⟨mE.mpr ⟨by omega,by omega,by omega⟩,?_⟩;simpa[Nat.mul_div_right p (by omega:0<2)] using ⟨r,e⟩}) (λ _ _ _ _ h=>by{dsimp at h;omega});have u:(primesLE (N/2)).card<=y.card+(Nat.sqrt N+1):=(C (λ p S=>by{by_cases h:Nat.sqrt N<p <;>[exact mem_union_left _ (l.mpr ⟨S,h⟩);exact mem_union_right _ (ae.mpr (by omega))]}:primesLE (N/2)⊆y∪range (Nat.sqrt N+1))).trans ((yJ _ _).trans_eq (by rw[card_range]));rw[primesLE_card_eq_primeCounting] at u;have w:0 < m:=nP (by omega);have o:0<log m:=Real.log_pos (by dsimp[m];exact_mod_cast (by omega:1<N/2));have j:=gL w (nR (Nat.div_le_self N 2));have G:(N:R)/2-1<=m:=by{have:=nR (by omega:N<=2*(N/2)+1);push_cast at this;linarith};have i:(0.34:R)*(N:R)/log N<=(primeCounting (N/2):R):=((dL (by positivity) o j).trans (dR (by{have:=log_two_gt_d9;have:=yT D;have:=gL (by linarith:(0:R)< m+1) (by{dsimp[m];exact_mod_cast (by omega:N/2+1<=N)}:m+1<=(N:R));nlinarith}) o.le)).trans (Chebyshev.pi_ge (N/2));have f:((Nat.sqrt N+1:ℕ):R)<=(0.04:R)*((N:R)/log N):=by{have P:(Nat.sqrt N:R)<=sqrt (N:R):=by{rw[le_sqrt (cN _) g.le,sq];exact_mod_cast Nat.sqrt_le N};have:=xP D;have:=yT D;rw[show (0.04:R)*((N:R)/log N)=((0.04:R)*(N:R))/log N by ring,lD t];push_cast;nlinarith};have Z:(y.card:R)<=((zE N).card:R):=nR M;have A:(primeCounting (N/2):R)<=(y.card:R)+((Nat.sqrt N+1:ℕ):R):=by{exact_mod_cast u};rw[show (3/10:R)*(N:R)/log N=(0.30:R)*((N:R)/log N) by ring];linarith [i,f,Z,A,show (0.34:R)*((N:R)/log N)=(0.34:R)*(N:R)/log N by ring]
lemma wK {N:ℕ} (F:10^25<=N):(3/10:R)*(N:R)/log N<=((zJ N).card:R):=by
 have t:=nP (zD (by norm_num) F);have zf:=zN F;have u:0<log N:=by{linarith};let w:=(primesLE N).filter (λ p=>N/8<p);let m:R:=((N/8:ℕ):R);have B:insert 1 w⊆zJ N:=λ y J=>by{rcases mI.mp J with rfl | E <;>[exact l.mpr ⟨mO.mpr ⟨le_rfl,by omega,by norm_num⟩,Or.inl rfl⟩;{simp only[w,l,mem_primesLE] at E;exact l.mpr ⟨mO.mpr ⟨E.1.2.one_le,E.1.1,E.1.2.eq_two_or_odd.resolve_left (by omega)⟩,Or.inr ⟨E.1.2,E.2⟩⟩}]};have k:w.card+1<=(zJ N).card:=by{rw[← xW (by simp only[w,l,mem_primesLE];intro h;exact Nat.not_prime_one h.1.2)];exact C B};have j:(primesLE N).card<=w.card+(primesLE (N/8)).card:=(C λ p hp=>by{by_cases h:N/8<p <;>[exact mem_union_left _ (l.mpr ⟨hp,h⟩);exact mem_union_right _ (mem_primesLE.mpr ⟨by omega,(mem_primesLE.mp hp).2⟩)]}).trans (yJ _ _);rw[primesLE_card_eq_primeCounting,primesLE_card_eq_primeCounting] at j;have L:=Chebyshev.pi_ge N;have G:=Chebyshev.pi_le_log4_mul_div (x:=m) (by dsimp[m];exact_mod_cast (by omega:1<N/8));rw[Nat.floor_natCast] at G;have f:(0.69:R)*(N:R)/log N<=(primeCounting N:R):=(dR (by have:=yT F;have H:=gL (by linarith:(0:R)<(N:R)+1) (by linarith:(N:R)+1<=2*(N:R));rw[log_mul (by norm_num) t.ne'] at H;have:=log_two_gt_d9;nlinarith) u.le).trans L;have e:(primeCounting (N/8):R)<=(0.38:R)*(N:R)/log N:=by{have r:0 < m:=nP (by omega);have S:m<=(N:R)/8:=by{have:(8*m)<=(N:R):=by{dsimp[m];exact_mod_cast (by omega:8*(N/8)<=N)};linarith};have K:(0.95:R)*log N<=log m:=by{have b:(N:R)/9<=m:=by{have:(10^24:R)<=(N:R):=by{exact_mod_cast (le_trans (by norm_num) F)};have:(N:R)<=8*m+7:=by{dsimp[m];exact_mod_cast (by omega:N<=8*(N/8)+7)};linarith};have U:log 9<=(2.78:R):=by{have I:=gL (by norm_num:(0:R)<9) (by norm_num:(9:R)<=16);rw[show (16:R)=2^4 by norm_num,log_pow] at I;push_cast at I;linarith [log_two_lt_d9]};linarith [gL (by positivity) b,log_div t.ne' (by norm_num:9≠(0:R)),U]};have v:log (sqrt m)=(1/2:R)*log m:=by{have s:=zZ.mpr r;have:log m=2*log (sqrt m):=by{rw[show log m=log (sqrt m*sqrt m) by rw[mul_self_sqrt r.le],log_mul s.ne' s.ne'];ring};linarith};have W:log 4<=(1.387:R):=by{rw[show (4:R)=2^2 by norm_num,log_pow];push_cast;linarith [log_two_lt_d9]};have Q:log 4*m/log (sqrt m)<=(0.37:R)*((N:R)/log N):=by{rw[v];exact (div_le_div₀ (by positivity) (mM W S (by positivity) (by norm_num)) (by positivity) (by linarith:(1/2:R)*((0.95:R)*log N)<=(1/2:R)*log m)).trans ((by ring:(1.387:R)*((N:R)/8)/((1/2:R)*((0.95:R)*log N))=(1.387/3.8:R)*((N:R)/log N)) ▸ V (by norm_num) (af t.le u.le))};have P:sqrt m<=(0.01:R)*((N:R)/log N):=by{have Y:=sqrt_le_sqrt (show m<=(N:R) by linarith);have:=xP F;rw[show (0.01:R)*((N:R)/log N)=((0.01:R)*(N:R))/log N by ring,lD u];nlinarith};linarith [G,Q,P,show (0.38:R)*((N:R)/log N)=(0.38:R)*(N:R)/log N by ring]};have D:(w.card:R)+1<=((zJ N).card:R):=by{exact_mod_cast k};have Z:(primeCounting N:R)<=(w.card:R)+(primeCounting (N/8):R):=by{exact_mod_cast j};rw[show (3/10:R)*(N:R)/log N=(0.30:R)*((N:R)/log N) by ring];linarith [f,e,D,Z,show (0.69:R)*(N:R)/log N=(0.69:R)*((N:R)/log N) by ring,show (0.38:R)*(N:R)/log N=(0.38:R)*((N:R)/log N) by ring]
lemma wL {N:ℕ} (D:10^25<=N):zB N<=(zE N).card:=by
 have h1:=(zV D).2;have h2:=wJ D;have w:(0:R)<=(N:R):=cN N;have y:0 < log N :=(by linarith [zN D]);have u:(zB N:R)<=((zE N).card:R):=by{have t:(N:R)/(40*log N)<=(3/10:R)*(N:R)/log N:=by{have:(N:R)/(40*log N)=(1/40:R)*((N:R)/log N) :=(by ring);have v:(3/10:R)*(N:R)/log N=(3/10:R)*((N:R)/log N) :=(by ring);rw[this,v];exact V (by norm_num) (af w y.le)};linarith};exact_mod_cast u
lemma wM {N:ℕ} (D:10^25<=N):zB N<=(zJ N).card:=by
 have h1:=(zV D).2;have h2:=wK D;have w:(0:R)<=(N:R):=cN N;have y:0 < log N :=(by linarith [zN D]);have u:(zB N:R)<=((zJ N).card:R):=by{have t:(N:R)/(40*log N)<=(3/10:R)*(N:R)/log N:=by{have:(N:R)/(40*log N)=(1/40:R)*((N:R)/log N) :=(by ring);have v:(3/10:R)*(N:R)/log N=(3/10:R)*((N:R)/log N) :=(by ring);rw[this,v];exact V (by norm_num) (af w y.le)};linarith};exact_mod_cast u
lemma xv {m n:ℕ} (_hm:3<=m) (E:m<=n) (D:10^25<=m*n):80*m+4000<=zB (m*n):=by
 have F:=(zV D).1;have y:0 < log (m*n:ℕ) :=(by linarith [zN D]);have r:(m:R)^2<=((m*n:ℕ):R) :=(by rw[sq];exact_mod_cast (Nat.mul_le_mul_left m E));have w:(m:R)<=sqrt ((m*n:ℕ):R) :=(by rw[le_sqrt (cN _) (cN _)];linarith);have s:=xP D;have v:(10^25:R)<=((m*n:ℕ):R) :=(by exact_mod_cast D);have t:(m:R)*log (m*n:ℕ)<=((m*n:ℕ):R)/10^5:=by
  calc (m:R)*log (m*n:ℕ)
   <=sqrt ((m*n:ℕ):R)*log (m*n:ℕ):=V w y.le
   _<=((m*n:ℕ):R)/10^5:=s
 have u:log (m*n:ℕ)<=((m*n:ℕ):R)/10^11:=yT D;have G:((80*m+4000:ℕ):R)<=(zB (m*n):R):=by{have:((80*m+4000:ℕ):R)<=((m*n:ℕ):R)/(45*log (m*n:ℕ)) :=(by rw[lD (by positivity)];push_cast at u t v ⊢;nlinarith);linarith};exact_mod_cast G
lemma xw {x:ℕ} (D:∀ p:ℕ,p.Prime->p ∣ x->p=2\/7 < p):zH x=f3:=by
 have h3:¬ 3 ∣ x:=λ h=>by rcases D 3 (by norm_num) h with w | y <;> omega
 have E:¬ 5 ∣ x:=λ h=>by rcases D 5 (by norm_num) h with w | y <;> omega
 have y:¬ 7 ∣ x:=λ h=>by rcases D 7 (by norm_num) h with w | y <;> omega
 simp[zH,h3,E,y]
lemma xD {N:ℕ} (G:10^25<=N) {e:ℕ} (he:e∈zE N):zH e=f3:=by
 simp only[zE,l,mE] at he;rcases he with ⟨⟨_,_,D⟩,hp,F⟩;have w:e=2*(e/2) :=(by omega);apply xw;intro q s y;rw[w] at y;rcases s.dvd_mul.mp y with t | u;{left;exact (pq s prime_two).mp t};{right;have E:q=e/2:=(pq s hp).mp u;have v:10<=Nat.sqrt N :=(by rw[Nat.le_sqrt];exact le_trans (by norm_num) G);omega}
lemma xE {N:ℕ} (H:10^25<=N) {y:ℕ} (D:y∈zJ N):zH y=f3:=by
 simp only[zJ,l] at D;apply xw;intro q v w;rcases D.2 with rfl | ⟨hp,F⟩;{exfalso;exact v.not_dvd_one w};{right;have E:q=y:=(pq v hp).mp w;have G:10<=N/8 :=(by omega);omega}
lemma wN {N:ℕ} (y:ℕ) (J:y∈oL N):((zE N).filter (λ e=>¬ Co y e)).card<=1:=by
 rw[card_le_one];intro v g w i;simp only[l,zE,mE] at g i;rcases g with ⟨⟨⟨_,_,P⟩,t,c⟩,r⟩;rcases i with ⟨⟨⟨_,_,M⟩,o,f⟩,s⟩;rcases mO.mp J with ⟨H,I,B⟩;have u:Co y 2:=Nat.coprime_two_right.mpr (Nat.odd_iff.mpr B);have j:v/2 ∣ y:=by{have A:v=2*(v/2) :=(by omega);rw[A] at r;by_contra D;exact r (u.mul_right (t.coprime_iff_not_dvd.mpr D).symm)};have k:w/2 ∣ y:=by{have b:w=2*(w/2) :=(by omega);rw[b] at s;by_contra D;exact s (u.mul_right (o.coprime_iff_not_dvd.mpr D).symm)};by_contra Q;have F:v/2≠w/2:=λ h=>Q (by omega);have K:Co (v/2) (w/2):=t.coprime_iff_not_dvd.mpr (λ h=>F ((pq t o).mp h));have p:(v/2)*(w/2) ∣ y:=K.mul_dvd_of_dvd_of_dvd j k;have G:(v/2)*(w/2)<=y:=le_of_dvd (by omega) p;have E:N < (v/2)*(w/2) :=(by have S:N < (Nat.sqrt N+1)*(Nat.sqrt N+1):=Nat.lt_succ_sqrt N;have:(Nat.sqrt N+1)*(Nat.sqrt N+1)<=(v/2)*(w/2):=Nat.mul_le_mul c f;omega);omega
lemma wO {N:ℕ} (H:10^25<=N) {q:ℕ} (hq:q∈zJ N):((eL N).filter (λ e=>¬ Co q e)).card<=3:=by
 rcases (l.mp hq).2 with rfl | ⟨h,G⟩
 . have u:(eL N).filter (λ e=>¬ Co 1 e)=∅:=by
    ext e;simp
   rw[u];simp
 have v:(eL N).filter (λ e=>¬ Co q e) ⊆
  ({2*q,4*q,6*q}:FN):=by
  intro e g;simp only[l,mE] at g;rcases g with ⟨⟨E,F,j⟩,p⟩;have w:q ∣ e :=(by by_contra r;exact p (h.coprime_iff_not_dvd.mpr r));have t:q%2=1:=by
   rcases h.eq_two_or_odd with rfl | ho;{omega}
   . exact ho
  have y:Co 2 q:=prime_two.coprime_iff_not_dvd.mpr (by omega);have i:2*q ∣ e:=y.mul_dvd_of_dvd_of_dvd (dvd_of_mod_eq_zero j) w;rcases i with ⟨k,hk⟩;have s:1<=k:=by{rcases k with _ | k;{simp at hk;omega};{omega}};have o:k < 4:=by{by_contra hge;have D:8*q<=2*q*k :=(by nlinarith);omega};simp only[mI,mem_singleton];interval_cases k;{left;omega};{right;left;omega};{right;right;omega}
 refine (C v).trans ?_;refine (card_insert_le (2*q) ({4*q,6*q}:FN)).trans ?_;refine (Nat.add_le_add_right (card_insert_le (4*q) ({6*q}:FN)) 1).trans ?_;simp
lemma wP {N:ℕ} (H:10^25<=N) {e:ℕ} (he:e∈eL N):((zJ N).filter (λ q=>¬ Co q e)).card<=1:=by
 rw[card_le_one];intro w r y s;simp only[l,zJ,mO] at r s;rcases r with ⟨⟨⟨_,K,_⟩,h1 | ⟨v,k⟩⟩,t⟩;{subst h1;simp at t};rcases s with ⟨⟨⟨_,G,_⟩,h2 | ⟨p,o⟩⟩,u⟩;{subst h2;simp at u};have g:w ∣ e :=(by by_contra h;exact t (v.coprime_iff_not_dvd.mpr h));have i:y ∣ e :=(by by_contra h;exact u (p.coprime_iff_not_dvd.mpr h));by_contra F;have A:Co w y:=v.coprime_iff_not_dvd.mpr (λ h=>F ((pq v p).mp h));have c:w*y ∣ e:=A.mul_dvd_of_dvd_of_dvd g i;have j:e<=N:=(mE.mp he).2.1;have f:w*y<=N:=(le_of_dvd (mE.mp he).1 c).trans j;have b:N < w*y :=(by have D:N/8+1<=w:=k;have B:N/8+1<=y:=o;have E:100<=N:=le_trans (by norm_num) H;nlinarith [div_add_mod N 8,mod_lt N (by omega:0 < 8)]);omega
def zL {m n:ℕ} (σ:Vs m n ≃ eL (m*n)) (v:Pm m n):ℕ:=if hv:v∈Vs m n then (σ ⟨v,hv⟩).1 else 1
def zM {m n:ℕ} (σ:Vs m n ≃ eL (m*n)) (T:FN):Finset (Pm m n):=(Us m n).filter (λ u=>∃ y∈T,∀ v∈gN m n u,Co y (zL σ v))
lemma wQ {m n:ℕ} (σ:Vs m n ≃ eL (m*n)) (T:Finset (oL (m*n))):(zM σ (T.image Subtype.val)).card=((Us m n).filter (λ u=>∃ y∈T,∀ v:Vs m n,gridAdj m n u v.1->Co y.1 (σ v).1)).card:=by
 congr 1;ext u;dsimp[zM];simp only[l,Subtype.exists];constructor;{rintro ⟨t,y,D,s⟩;rcases aH.mp D with ⟨o,w,p,rfl⟩;refine ⟨t,o.1,o.2,w,λ v r=>?_⟩;have j:=(mem_gridNeighbors t).mpr r;have hc:=s v j;simpa[zL,v.2] using hc};{rintro ⟨t,o,w,p,s⟩;refine ⟨t,o,aH.mpr ⟨⟨o,w⟩,p,rfl⟩,λ v j=>?_⟩;have k:v∈Vs m n:=(l.mp j).1;have r:=(mem_gridNeighbors t).mp j;simpa[zL,k] using s ⟨v,k⟩ r}
lemma wR {m n:ℕ} (Y:3<=m) (L:m<=n) (Q:10^25<=m*n) (σ:Vs m n ≃ eL (m*n)) {E:FN} (F:E⊆zJ (m*n)) (_hO_card:E.card=zB (m*n)) {T:FN} (H:T⊆oL (m*n)) (I:(T∩E).Nonempty):T.card<=(zM σ T).card:=by
 obtain ⟨q,hq⟩:=I;rcases mem_inter.mp hq with ⟨z8,z9⟩;let o:=(eL (m*n)).filter (λ e=>¬ Co q e);let p:=Us m n \ zM σ T;have z0:p.card<=12:=(C (λ u K=>by{rcases a7.mp K with ⟨i,k⟩;simp only[zM,l,not_and,not_exists] at k;have t:=k i q z8;push Not at t;rcases t with ⟨v,D,S⟩;have s:=(l.mp D).1;exact ab.mpr ⟨zL σ v,l.mpr ⟨by{simp only[zL,dif_pos s];exact (σ ⟨v,s⟩).2},S⟩,l.mpr ⟨i,v,D,rfl⟩⟩}:p⊆o.biUnion (λ e=>(Us m n).filter (λ u=>∃ v∈gN m n u,zL σ v=e)))).trans (card_biUnion_le.trans ((sL (λ e he=>by{by_cases B:e∈eL (m*n) <;>[{let U:=(σ.symm ⟨e,B⟩).1;exact (C (λ u K=>by{rcases l.mp K with ⟨i,v,D,z5⟩;have s:=(l.mp D).1;have z2:v=U:=congrArg Subtype.val (by{have:=σ.symm_apply_apply ⟨v,s⟩;rw[← this];congr 1;exact zO (by simpa[zL,s] using z5)}:⟨v,s⟩=σ.symm ⟨e,B⟩);rw[z2] at D;exact l.mpr ⟨i,(mem_gridNeighbors i).mp D⟩})).trans (card_whiteNeighbors_le_four U)};{simp only[o,l] at he;exact absurd he.1 B}]})).trans ((by simp:∑ _e∈o,4=o.card*4).trans_le ((Nat.mul_le_mul_right 4 (wO Q (F z9))).trans_eq (by norm_num)))));by_cases A:p.Nonempty;{obtain ⟨u,K⟩:=A;have i:=(a7.mp K).1;let w:=E.filter (λ y=>∀ v∈gN m n u,Co y (zL σ v));have j:w⊆oL (m*n) \ T:=λ y J=>a7.mpr ⟨(l.mp (F (l.mp J).1)).1,λ P=>X.mp (by{rw[X];intro y P f;exact (a7.mp K).2 (l.mpr ⟨i,y,P,(l.mp f).2⟩)}:Disjoint T w) P J⟩;have zb:(E \ w).card<=4:=(C λ y J=>by{rcases a7.mp J with ⟨f,G⟩;simp only[w,l,not_and] at G;have t:=G f;push Not at t;rcases t with ⟨v,D,S⟩;exact ab.mpr ⟨v,D,l.mpr ⟨F f,S⟩⟩}).trans (card_biUnion_le.trans ((sL λ v D=>wP Q (by simp only[zL,dif_pos (l.mp D).1];exact (σ ⟨v,(l.mp D).1⟩).2)).trans ((show (∑ _v∈gN m n u,1)=(gN m n u).card by simp).trans_le (c4 u))));have zc:=xv Y L Q;have zf:E.card<=w.card+(E \ w).card:=(C λ x Z=>by{by_cases W:x∈w <;>[exact mem_union_left _ W;exact mem_union_right _ (a7.mpr ⟨Z,W⟩)]}).trans (yJ _ _);have za:=le_trans (by omega:12<=w.card) (C j);have z4:(oL (m*n)).card=(Us m n).card:=by{rw[card_oddLabels,card_U_set]};have ze:T.card+(oL (m*n) \ T).card=(oL (m*n)).card:=by{rw[cS H];have:=C H;omega};have zd:(zM σ T).card+p.card=(Us m n).card:=by{have r:zM σ T⊆Us m n:=filter_subset _ _;rw[cS r];have:=C r;omega};omega};{rw[not_nonempty_iff_eq_empty] at A;have c:(zM σ T).card=(Us m n).card:=le_antisymm (C (filter_subset _ _)) (C (λ u K=>by{by_contra z6;have M:u∈p:=a7.mpr ⟨K,z6⟩;rw[A] at M;exact (yN u) M}));rw[c,card_U_set,← card_oddLabels];exact C H}
lemma wS {m n:ℕ} (σ:Vs m n ≃ eL (m*n)) {D:Finset (Pm m n)} (F:D⊆Vs m n) (E:∀ v∈D,zL σ v∈zE (m*n)) (I:zB (m*n)<=(zC D).card+4*m) {y:ℕ} (J:y∈oL (m*n)):zB (m*n)-4*m-4<=((zC D).filter (λ u=>∀ v∈gN m n u,Co y (zL σ v))).card:=by
 let w:=(zC D).filter (λ u=>∀ v∈gN m n u,Co y (zL σ v));let t:=D.filter (λ v=>¬ Co y (zL σ v));have r:t.card<=1:=(card_le_card_of_injOn (zL σ) (λ v h=>by{simp only[mem_coe,t,l] at h;exact l.mpr ⟨E v h.1,h.2⟩}) (λ f i g j G=>by{have A:=F (l.mp i).1;have b:=F (l.mp j).1;simp only[zL,dif_pos A,dif_pos b] at G;exact congrArg Subtype.val (σ.injective (zO G))})).trans (wN y J);have K:(zC D \ w).card<=4:=(C (λ u hu=>by{rcases a7.mp hu with ⟨s,k⟩;simp only[w,l,not_and] at k;have p:=k s;push Not at p;rcases p with ⟨v,h,M⟩;exact ab.mpr ⟨v,l.mpr ⟨(l.mp s).2 h,M⟩,l.mpr ⟨(l.mp s).1,(mem_gridNeighbors (l.mp s).1).mp h⟩⟩}:zC D \ w⊆t.biUnion (λ v=>(Us m n).filter (λ u=>gridAdj m n u v)))).trans (card_biUnion_le.trans ((sL (λ v _=>card_whiteNeighbors_le_four v)).trans ((by simp:∑ _v∈t,4=t.card*4).trans_le ((Nat.mul_le_mul_right 4 r).trans_eq (by norm_num)))));have H:w⊆zC D:=filter_subset _ _;have:=cS H;have:=C H;change zB (m*n)-4*m-4<=w.card;omega
def Y (M:zA):ℕ:=(if M.1 then 1 else 2)*(if M.2.1 then 1 else 4)*(if M.2.2 then 1 else 6)
lemma aL (M:zA):1<=Y M:=by
 rcases M with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide
lemma ax (M:zA):Y M<=48:=by
 rcases M with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide
def a8 (A D:zA):Bool:=!(A.1 && D.1) && !(A.2.1 && D.2.1) && !(A.2.2 && D.2.2)
lemma aM (D:zA):a8 f3 D=true:=by
 rcases D with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide
lemma xx {x y:ℕ} (F:0<x) (E:x%2=1\/y%2=1) (hk:a8 (zH x) (zH y)=true):Co x y<->∀ q∈pF (x),¬ q ∣ y:=⟨λ j q D f=>(pM (l.mp D).1).not_dvd_one (j ▸ Nat.dvd_gcd (dvd_of_mem_primeFactors (l.mp D).1) f),λ i=>by{by_contra b;obtain ⟨p,w,s,r⟩:=Nat.Prime.not_coprime_iff_dvd.mp b;have A:11<=p:=by{by_contra hlt;have c:p<=10:=by{omega};simp only[a8,zH,Bool.and_eq_true,Bool.not_eq_true'] at hk;interval_cases p <;> first | exact absurd w (by decide) | (rcases E with h | h <;> omega) | simp[s,r] at hk};exact i p (l.mpr ⟨mem_primeFactors.mpr ⟨w,s,F.ne'⟩,A⟩) r}⟩
lemma b6 {N y e:ℕ} (B:y∈oL N) (_he:e∈eL N) (k:a8 (zH y) (zH e)=true):Co y e<->∀ q∈pF (y),¬ q ∣ e:=
 xx (mO.mp B).1 (Or.inl (mO.mp B).2.2) k
lemma wT {A D:zA}:a8 A D=true->a8 D A=true:=by rcases A with ⟨a,b,c⟩;rcases D with ⟨d,e,f⟩;revert a b c d e f;decide
lemma aW {N y e:ℕ} (D:y∈oL N) (he:e∈eL N) (k:a8 (zH y) (zH e)=true):Co y e<->∀ q∈pF (e),¬ q ∣ y:=
 Nat.coprime_comm.trans (xx (mE.mp he).1 (Or.inr (mO.mp D).2.2) (wT k))
lemma c5 (N q b:ℕ) (F:0<q) (hb:b<q):|(((Icc 1 N).filter (λ x=>x%q=b)).card:R)-(N:R)/(q:R)|<=1:=by
 let S:=(Icc 1 N).filter (λ x=>x%q=b);have s:N/q<=S.card/\S.card<=N/q+1:=by
  by_cases z0:b=0;{subst z0;rw[show S.card=(Icc 1 (N/q)).card from card_bij (λ x _=>x/q) (λ x K=>by{rcases l.mp K with ⟨y,B⟩;have D:=(ag.mp y).1;have:=div_add_mod x q;have G:x=q*(x/q):=by{linarith};have i:1<=x/q:=by{rcases hq':x/q with _ | _ <;>[{rw[hq',mul_zero] at G;omega};omega]};exact ag.mpr ⟨i,Nat.div_le_div_right (ag.mp y).2⟩}) (λ o t p u r=>by{rw[← div_add_mod o q,← div_add_mod p q,r,(l.mp t).2,(l.mp u).2]}) (λ k e=>by{simp only[ag] at e;exact ⟨k*q,l.mpr ⟨ag.mpr ⟨by nlinarith,(Nat.mul_le_mul_right q e.2).trans (div_mul_le_self N q)⟩,Nat.mul_mod_left k q⟩,Nat.mul_div_left k F⟩}),Nat.card_Icc,Nat.add_sub_cancel];omega}
  . exact ⟨(card_range (N/q)) ▸ card_le_card_of_injOn (λ k=>k*q+b) (λ k e=>by{simp only[mem_coe,ae] at e;have E:(k+1)*q<=N:=(Nat.mul_le_mul_right q e).trans (div_mul_le_self N q);refine l.mpr ⟨ag.mpr ⟨by dsimp;omega,by dsimp;nlinarith⟩,?_⟩;rw[Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod];exact mod_eq_of_lt hb}) (λ _ _ _ _ r=>by{dsimp at r;nlinarith}),(card_range (N/q+1)) ▸ card_le_card_of_injOn (λ x=>x/q) (λ x K=>ae.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ag.mp (l.mp K).1).2))) (λ o t p u r=>by{dsimp at r;rw[← div_add_mod o q,← div_add_mod p q,r,(l.mp t).2,(l.mp u).2]})⟩
 have v:=nP F;have c:(N:R)/(q:R)-1<((N/q:ℕ):R):=by{rw[sub_lt_iff_lt_add,y_ v];have:=div_add_mod N q;have:=mod_lt N F;exact_mod_cast (by nlinarith:N<(N/q+1)*q)};have A:((N/q:ℕ):R)<=(N:R)/(q:R):=(lD v).mpr (by exact_mod_cast div_mul_le_self N q);exact yB.mpr ⟨by linarith [nR s.1],by linarith [(by exact_mod_cast s.2:(S.card:R)<=((N/q:ℕ):R)+1)]⟩
def aE (D:Bool) (M:zA):FN:=(range 210).filter (λ r=>(r%2 == 1)=D/\zH r=M)
lemma bx (D:Bool) (M:zA):(aE D M).card=Y M:=by
 cases D <;> rcases M with ⟨a,b,c⟩ <;> cases a <;> cases b <;> cases c <;> decide +kernel
lemma bW (x:ℕ):zH (x%210)=zH x:=by
 have h3:(3 ∣ x%210)<->3 ∣ x:=dvd_mod_iff (by norm_num:3 ∣ 210);have D:(5 ∣ x%210)<->5 ∣ x:=dvd_mod_iff (by norm_num:5 ∣ 210);have E:(7 ∣ x%210)<->7 ∣ x:=dvd_mod_iff (by norm_num:7 ∣ 210);simp only[zH,h3,D,E]
lemma c8 (x:ℕ):(x%210)%2=x%2:=by
 omega
def J (N:ℕ) (D:Bool) (M:zA):FN:=(if D then oL N else eL N).filter (λ x=>zH x=M)
lemma aC {N:ℕ} {D:Bool} {M:zA} {x:ℕ}:x∈J N D M ↔ x∈Icc 1 N/\((x%210)%2 == 1)=D/\zH (x%210)=M:=by
 simp only[J,l,ag,bW,c8];cases D <;> simp[mO,mE,and_assoc]
lemma ai (N d:ℕ) (G:0<d) (I:Co d 210) (D:Bool) (M:zA):|(((J N D M).filter (λ x=>d ∣ x)).card:R)-(Y M:R)/210*(N:R)/(d:R)|<=(Y M:R):=by
 have w:Co 210 d:=I.symm;let b:ℕ->ℕ:=λ r=>(chineseRemainder w r 0).1;have t:∀ r,b r<210*d:=λ r=>Nat.chineseRemainder_lt_mul w r 0 (by norm_num) G.ne';have y:∀ r,b r ≡ r [MOD 210]:=λ r=>(chineseRemainder w r 0).2.1;have p:∀ r,b r ≡ 0 [MOD d]:=λ r=>(chineseRemainder w r 0).2.2;have S:(J N D M).filter (λ x=>d ∣ x)=(aE D M).biUnion (λ r=>(Icc 1 N).filter (λ x=>x%(210*d)=b r)):=by{ext x;simp only[l,aC,ab,ag];constructor;{rintro ⟨⟨E,L,K⟩,B⟩;refine ⟨x%210,l.mpr ⟨ae.mpr (mod_lt x (by norm_num)),L,K⟩,E,?_⟩;have f:x ≡ b (x%210) [MOD (210*d)]:=(Nat.modEq_and_modEq_iff_modEq_mul w).mp ⟨(ModEq.trans (by simp[ModEq]) (y (x%210)).symm),(ModEq.trans (Nat.modEq_zero_iff_dvd.mpr B) (p (x%210)).symm)⟩;rwa[ModEq,mod_eq_of_lt (t _)] at f};{rintro ⟨r,H,E,i⟩;have Q:=l.mp H;have s:x%210=r:=by{have Z:=(ModEq.of_mul_right d (by rw[ModEq,i,mod_eq_of_lt (t r)])).trans (y r);simpa[ModEq,mod_eq_of_lt (ae.mp Q.1)] using Z};exact ⟨⟨E,s ▸ Q.2.1,s ▸ Q.2.2⟩,Nat.modEq_zero_iff_dvd.mp ((ModEq.of_mul_left 210 (by rw[ModEq,i,mod_eq_of_lt (t r)])).trans (p r))⟩}};rw[S,yF (λ u hu v F P=>by{change Disjoint _ _;rw[X];intro x A c;exact P (by{have hu':(b u)%210=u:=by{have:=y u;rw[ModEq] at this;rw[this,mod_eq_of_lt (ae.mp (l.mp hu).1)]};have F':(b v)%210=v:=by{have:=y v;rw[ModEq] at this;rw[this,mod_eq_of_lt (ae.mp (l.mp F).1)]};rw[← hu',← F',((l.mp A).2.symm.trans (l.mp c).2)]})})];have j:(∑ r∈aE D M,(((Icc 1 N).filter (λ x=>x%(210*d)=b r)).card:R))-(Y M:R)/210*(N:R)/(d:R)=∑ r∈aE D M,((((Icc 1 N).filter (λ x=>x%(210*d)=b r)).card:R)-(N:R)/((210*d:ℕ):R)):=by{rw[zU,am,bx,nsmul_eq_mul];push_cast;ring};push_cast;rw[j];exact (Finset.abs_sum_le_sum_abs _ _).trans ((sL (λ r _=>c5 N (210*d) (b r) (by omega) (t r))).trans_eq (by rw[am,bx,nsmul_eq_mul,mul_one]))
lemma xF (N:ℕ) (D:Bool) (M:zA):|((J N D M).card:R)-(Y M:R)/210*(N:R)|<=48:=by
 have h:=ai N 1 (by norm_num) (by norm_num) D M;have o:(J N D M).filter (λ y=>1 ∣ y)=J N D M:=by{ext y;simp};rw[o] at h;simp at h;exact h.trans (nR (ax M))
def I (N:ℕ) (y:FN) (A:zA):FN:=if A=f3 then J N true A \ y else J N true A
def E (N:ℕ) (F:FN) (D:zA):FN:=if D=f3 then J N false D \ F else J N false D
lemma aN {N:ℕ} {D:Bool} {A B:zA} (v:A≠B):Disjoint (J N D A) (J N D B):=by
 rw[X];intro x w y;have h1:=(l.mp w).2;have h2:=(l.mp y).2;exact v (h1.symm.trans h2)
lemma bb {N:ℕ} {y:FN} {A B:zA} (v:A≠B):Disjoint (I N y A) (I N y B):=by
 have w:=@aN N true _ _ v;refine w.mono ?_ ?_;{dsimp[I];split_ifs <;> [exact sD;exact Finset.Subset.rfl]};{dsimp[I];split_ifs <;> [exact sD;exact Finset.Subset.rfl]}
lemma bc {N:ℕ} {D:FN} {A B:zA} (w:A≠B):Disjoint (E N D A) (E N D B):=by
 have y:=@aN N false _ _ w;refine y.mono ?_ ?_;{dsimp[E];split_ifs <;> [exact sD;exact Finset.Subset.rfl]};{dsimp[E];split_ifs <;> [exact sD;exact Finset.Subset.rfl]}
lemma aR {N:ℕ} {w:FN} (D:10^25<=N) (t:w⊆zJ N):univ.biUnion (I N w)=oL N \ w:=by
 ext y;simp only[ab,O,true_and,a7];constructor;{rintro ⟨A,s⟩;dsimp[I] at s;split_ifs at s with o;{rcases a7.mp s with ⟨r,v⟩;exact ⟨(l.mp r).1,v⟩};{refine ⟨(l.mp s).1,λ v=>o ?_⟩;have p:zH y=A:=(l.mp s).2;rw[← p];exact xE D (t v)}}
 . rintro ⟨u,v⟩;refine ⟨zH y,?_⟩;dsimp[I];split_ifs with o
   . exact a7.mpr ⟨l.mpr ⟨u,rfl⟩,v⟩
   . exact l.mpr ⟨u,rfl⟩
lemma aS {N:ℕ} {F:FN} (G:10^25<=N) (v:F⊆zE N):univ.biUnion (E N F)=eL N \ F:=by
 ext e;simp only[ab,O,true_and,a7];constructor;{rintro ⟨D,u⟩;dsimp[E] at u;split_ifs at u with r;{rcases a7.mp u with ⟨t,w⟩;exact ⟨(l.mp t).1,w⟩};{refine ⟨(l.mp u).1,λ w=>r ?_⟩;have s:zH e=D:=(l.mp u).2;rw[← s];exact xD G (v w)}}
 . rintro ⟨y,w⟩;refine ⟨zH e,?_⟩;dsimp[E];split_ifs with r
   . exact a7.mpr ⟨l.mpr ⟨y,rfl⟩,w⟩
   . exact l.mpr ⟨y,rfl⟩
lemma az {N:ℕ} {F:FN} (G:10^25<=N) (w:F⊆zE N) (y:F.card=zB N):zB N+∑ D:zA,(E N F D).card=N/2:=by
 have v:F⊆eL N:=λ e he=>(l.mp (w he)).1;have u:∑ D:zA,(E N F D).card=(eL N \ F).card :=(by rw[← yF (λ D₁ _ D₂ _ hne=>bc hne),aS G w]);rw[u,cS v,card_evenLabels,y];have:=C v;rw[card_evenLabels,y] at this;omega
def aj:zA ≃ Fin 8 where
 toFun M:=⟨(if M.1 then 4 else 0)+(if M.2.1 then 2 else 0)+(if M.2.2 then 1 else 0),by
  rcases M with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide⟩
 invFun k:=(k.val/4 == 1,(k.val/2)%2 == 1,k.val%2 == 1)
 left_inv M:=by rcases M with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;> decide
 right_inv k:=by fin_cases k <;> decide
def an (m n:ℕ) (F:FN) (D:zA):ℕ:=zB (m*n)+∑ M'∈UF (λ M':zA=>aj M' < aj D),(E (m*n) F M').card
def al (m n:ℕ) (F:FN) (D:zA):ℕ:=an m n F D+(E (m*n) F D).card
lemma ak {m n:ℕ} {F:FN} (D:zA):al m n F D-an m n F D=(E (m*n) F D).card:=by
 dsimp[al];omega
lemma aF {m n:ℕ} {D:FN} {y v:zA} (o:aj y < aj v):al m n D y<=an m n D v:=by
 dsimp[al,an];let t:=UF (λ w:zA=>aj w < aj y);let j:=UF (λ w:zA=>aj w < aj v);have r:insert y t⊆j:=by
  intro w u;rcases mI.mp u with rfl | u
  . exact l.mpr ⟨O _,o⟩
  . exact l.mpr ⟨O _,lt_trans (l.mp u).2 o⟩
 have p:y∉t :=(by simp only[t,l,O,true_and];exact lt_irrefl _);have s:∑ w∈t,(E (m*n) D w).card+(E (m*n) D y).card=∑ w∈insert y t,(E (m*n) D w).card :=(by rw[sum_insert p,add_comm]);have k:∑ w∈insert y t,(E (m*n) D w).card <=
  ∑ w∈j,(E (m*n) D w).card :=sum_le_sum_of_subset r
 rw[← s] at k;dsimp[t,j] at k;omega
lemma aA {m n:ℕ} {F:FN} (G:10^25<=m*n) (w:F⊆zE (m*n)) (y:F.card=zB (m*n)) (D:zA):al m n F D<=(Vs m n).card:=by
 dsimp[al,an];let S:=UF (λ M':zA=>aj M' < aj D);have u:D∉S :=(by simp only[S,l,O,true_and];exact lt_irrefl _);have v:∑ M'∈S,(E (m*n) F M').card+(E (m*n) F D).card=∑ M'∈insert D S,(E (m*n) F M').card :=(by rw[sum_insert u,add_comm]);have t:∑ M'∈insert D S,(E (m*n) F M').card <=
  ∑ M':zA,(E (m*n) F M').card :=sum_le_sum_of_subset (sU _)
 have s:=az G w y;rw[card_V_set];rw[← v] at t;dsimp[S] at t;omega
def a4 (m n:ℕ):Finset (Pm m n):=zG m n 0 (zB (m*n))
def L (m n:ℕ) (E:FN) (D:zA):Finset (Pm m n):=zG m n (an m n E D) (al m n E D)
lemma ap (m n:ℕ) (E:FN) (D:zA):Disjoint (a4 m n) (L m n E D):=xM (by dsimp[an];omega)
lemma aO {m n:ℕ} {D:FN} {w y:zA} (v:w≠y):Disjoint (L m n D w) (L m n D y):=by
 rcases lt_trichotomy (aj w) (aj y) with u | s | t
 . exact xM (aF u)
 . exact False.elim (v (aj.injective s))
 . exact (xM (aF t)).symm
def Mp (p:R) (a d:Bool):R:=if a then (if d then 0 else 1/p) else (if d then 1/p else 1-2/p)
def aG (A D:zA):R:=Mp 3 A.1 D.1*Mp 5 A.2.1 D.2.1*Mp 7 A.2.2 D.2.2
def a5 (N:ℕ) (A D:zA):R:=(N:R)/2*aG A D-(if A=f3/\D=f3 then (zB N:R) else 0)
lemma bF {p:R} (hp:2<=p) (a d:Bool):0<=Mp p a d:=by
 cases a <;> cases d <;> simp only[Mp,ite_true,ite_false,Bool.false_eq_true];{rw[yA,div_le_one (by linarith)];exact hp};{positivity};{positivity}
 . exact le_rfl
lemma c6 (A D:zA):0<=aG A D:=by
 dsimp[aG];exact zR (zR (bF (by norm_num) _ _) (bF (by norm_num) _ _))
  (bF (by norm_num) _ _)
lemma b7 {A D:zA} (h:a8 A D=false):aG A D=0:=by
 rcases A with ⟨E,u,w⟩;rcases D with ⟨F,v,y⟩;dsimp[a8] at h;dsimp[aG,Mp];cases E <;> cases F <;> simp at h ⊢;{cases u <;> cases v <;> simp at h ⊢;{cases w <;> cases y <;> simp at h ⊢};{cases w <;> cases y <;> simp at h ⊢};{cases w <;> cases y <;> simp at h ⊢}};{cases u <;> cases v <;> simp at h ⊢;{cases w <;> cases y <;> simp at h ⊢};{cases w <;> cases y <;> simp at h ⊢};{cases w <;> cases y <;> simp at h ⊢}};{cases u <;> cases v <;> simp at h ⊢;{cases w <;> cases y <;> simp at h ⊢};{cases w <;> cases y <;> simp at h ⊢};{cases w <;> cases y <;> simp at h ⊢}}
lemma bG:aG f3 f3=1/7:=by
 simp[aG,Mp];norm_num
lemma bX {N:ℕ} (t:10^25<=N) (A D:zA):0<=a5 N A D:=by
 dsimp[a5];by_cases u:A=f3/\D=f3
 . rw[if_pos u,u.1,u.2,bG];have E:=(zV t).2;have w:=zN t;have v:(0:R) < N :=(by exact_mod_cast (zD (by positivity) t))
   have y:(zB N:R)<=(N:R)/28:=by
    calc (zB N:R)<=(N:R)/(40*log N):=E
     _<=(N:R)/28:=by gcongr;linarith
   linarith
 {rw[if_neg u,sub_zero];exact zR (af (cN N) (by norm_num)) (c6 A D)}
lemma b8 {N:ℕ} {A D:zA} (h:0 < a5 N A D):a8 A D=true:=by
 by_contra hc;have y:a8 A D=false:=Bool.eq_false_iff.mpr hc;have E:=b7 y;dsimp[a5] at h;rw[E] at h;split_ifs at h <;> linarith [cast_nonneg (α:=R) (zB N)]
lemma bz (f:Bool->R):(∑ b:Bool,f b)=f false+f true:=by
 rw[Fintype.sum_bool,add_comm]
lemma c9 (f:zA->R):(∑ M:zA,f M)=∑ D:Bool,∑ b2:Bool,∑ b3:Bool,f (D,b2,b3):=by
 rw[Fintype.sum_prod_type];refine a0 rfl (λ D _=>?_);rw[Fintype.sum_prod_type]
lemma ca (A:zA):∑ D:zA,aG A D=(Y A:R)/105:=by
 rw[c9];rcases A with ⟨E,F,G⟩;simp only[aG,bz,Mp];cases E <;> cases F <;> cases G <;> norm_num [Y]
lemma cb (D:zA):∑ A:zA,aG A D=(Y D:R)/105:=by
 rw[c9];rcases D with ⟨E,F,G⟩;simp only[aG,bz,Mp];cases E <;> cases F <;> cases G <;> norm_num [Y]
lemma bA (N:ℕ) (A:zA):∑ D:zA,a5 N A D=(Y A:R)/210*(N:R)-(if A=f3 then (zB N:R) else 0):=by
 simp only[a5,zU,← zF,ca];by_cases w:A=f3 <;> simp[w] <;> ring
lemma bB (N:ℕ) (D:zA):∑ A:zA,a5 N A D=(Y D:R)/210*(N:R)-(if D=f3 then (zB N:R) else 0):=by
 simp only[a5,zU,← zF,cb];by_cases w:D=f3 <;> simp[w] <;> ring
lemma xy {N:ℕ} (D:Bool) {w:FN} (v:w⊆if D then zJ N else zE N) (u:w.card=zB N) (F:10^25<=N) (M:zA):|((if D then I N w M else E N w M).card:R)-((Y M:R)/210*(N:R)-(if M=f3 then (zB N:R) else 0))|<=48:=by
 have o:=xF N D M;have p:((if D then I N w M else E N w M).card:R)-((Y M:R)/210*(N:R)-(if M=f3 then (zB N:R) else 0))=((J N D M).card:R)-(Y M:R)/210*(N:R):=by{cases D;{simp only[I,E,Bool.false_eq_true,ite_false] at v ⊢;by_cases hM:M=f3 <;>[{subst hM;simp only[ite_true];have s:w⊆J N false f3:=λ e k=>l.mpr ⟨(l.mp (v k)).1,xD F (v k)⟩;rw[cS s,cast_sub (C s),u];ring};{simp only[hM,ite_false];ring}]};{simp only[I,E,ite_true] at v ⊢;by_cases hM:M=f3 <;>[{subst hM;simp only[ite_true];have s:w⊆J N true f3:=λ y k=>l.mpr ⟨(l.mp (v k)).1,xE F (v k)⟩;rw[cS s,cast_sub (C s),u];ring};{simp only[hM,ite_false];ring}]}};rwa[p]
lemma aX {N:ℕ} {w:FN} (v:w⊆zJ N) (u:w.card=zB N) (E:10^25<=N) (A:zA):|((I N w A).card:R)-∑ D:zA,a5 N A D|<=48:=by rw[bA];exact xy true v u E A
lemma aY {N:ℕ} {F:FN} (y:F⊆zE N) (w:F.card=zB N) (G:10^25<=N) (D:zA):|((E N F D).card:R)-∑ A:zA,a5 N A D|<=48:=by rw[bB];exact xy false y w G D
lemma au {N:ℕ} {y:FN} (u:y⊆zJ N) (v:y.card=zB N) (p:10^25<=N) (A:zA):0 < (I N y A).card:=by
 have w:=(yB.mp (aX u v p A)).1;rw[bA] at w;have D:(1:R)<=Y A :=(by exact_mod_cast aL A);have s:(10^25:R)<=N :=(by exact_mod_cast p);have E:=(zV p).2;have r:=zN p;have t:(zB N:R)<=(N:R)/2000:=by
  calc (zB N:R)<=(N:R)/(40*log N):=E
   _<=(N:R)/2000:=by gcongr;linarith
 have F:(0:R) < ((I N y A).card:R) :=(by split_ifs at w <;> nlinarith);exact_mod_cast F
lemma bY (k m:ℕ) (hk:1<=k):∑ j∈range (m+1),(-1:R)^j*(k.choose j:R)=(-1:R)^m*((k-1).choose m:R):=by
 induction m with
 | zero=>simp
 | succ m ih =>
  rw[sum_range_succ,ih];have y:k=(k-1)+1 :=(by omega);have w:k.choose (m+1)=(k-1).choose m+(k-1).choose (m+1) :=(by conv_lhs=>rw[y,Nat.choose_succ_succ]);rw[w];push_cast;rw[pow_succ];ring
lemma ar {S:FN} (g:∀ q∈S,q.Prime) {y:ℕ}:(∏ q∈S,q) ∣ y<->∀ q∈S,q ∣ y:=by
 induction S using Finset.induction with
 | empty=>simp
 | @insert a S ha ih =>
  rw[prod_insert ha];have w:a.Prime:=g a (mem_insert_self a S);have v:∀ q∈S,q.Prime:=λ q s=>g q (mem_insert_of_mem s);have o:=ih v;constructor
  . intro r q s;rcases mI.mp s with rfl | j
    . exact dvd_trans (dvd_mul_right q _) r
    . exact o.mp (dvd_trans (dvd_mul_left _ _) r) q j
  . intro p;have u:a ∣ y:=p a (mem_insert_self a S);have t:(∏ q∈S,q) ∣ y:=o.mpr (λ q s=>p q (mem_insert_of_mem s))
    have k:Co a (∏ q∈S,q):=by
     refine Coprime.prod_right (λ q s=>?_);have i:a≠q:=λ h=>ha (h ▸ s)
     exact w.coprime_iff_not_dvd.mpr (λ D =>
      i ((pq w (v q s)).mp D))
    exact k.mul_dvd_of_dvd_of_dvd u t
lemma bt (Q:FN) (E:∀ q∈Q,q.Prime) (y r:ℕ) (I:1<=r):∑ S∈Q.powerset.filter (λ S=>S.card<=2*r-1),(-1:R)^S.card*(if (∏ q∈S,q) ∣ y then 1 else 0)<=(if ∀ q∈Q,¬ q ∣ y then (1:R) else 0):=by
 let D:=Q.filter (λ q=>q ∣ y);have A:∀ S∈Q.powerset.filter (λ S=>S.card<=2*r-1),(-1:R)^S.card*(if (∏ q∈S,q) ∣ y then 1 else 0)=if S∈D.powerset.filter (λ S=>S.card<=2*r-1) then (-1:R)^S.card else 0:=λ S K=>by{have G:=aq.mp (l.mp K).1;have e:∀ q∈S,q.Prime:=λ q f=>E q (G f);by_cases hd:(∏ q∈S,q) ∣ y <;>[rw[if_pos hd,mul_one,if_pos (l.mpr ⟨aq.mpr (λ q f=>l.mpr ⟨G f,(ar e).mp hd q f⟩),(l.mp K).2⟩)];rw[if_neg hd,mul_zero,if_neg (λ F=>hd ((ar e).mpr (λ q f=>(l.mp (aq.mp (l.mp F).1 f)).2)))]]};have p:∑ S∈Q.powerset.filter (λ S=>S.card<=2*r-1),(-1:R)^S.card*(if (∏ q∈S,q) ∣ y then 1 else 0)=∑ S∈D.powerset.filter (λ S=>S.card<=2*r-1),(-1:R)^S.card:=by{rw[a0 rfl A,← sum_filter];congr 1;ext S;simp only[l,aq];exact ⟨λ ⟨⟨_,w⟩,v,_⟩=>⟨v,w⟩,λ ⟨v,w⟩=>⟨⟨v.trans (filter_subset _ Q),w⟩,v,w⟩⟩};rw[p];by_cases Z:D=∅ <;>[{rw[if_pos (λ q f c=>by{have:q∈D:=l.mpr ⟨f,c⟩;rw[Z] at this;exact (yN q) this}),Z,Finset.powerset_empty];simp[Finset.filter_singleton]};{have k:=z_.mpr Z;rw[if_neg (λ o=>let ⟨q,P⟩:=k;o q (l.mp P).1 (l.mp P).2),show D.powerset.filter (λ S=>S.card<=2*r-1)=(range (2*r)).biUnion (λ j=>(pC D) j) by{ext S;simp only[l,aq,ab,ae,mP];exact ⟨λ ⟨v,_⟩=>⟨S.card,by omega,v,rfl⟩,λ ⟨_,_,v,h⟩=>⟨v,by{rw[h];omega}⟩⟩},sum_biUnion (λ i _ j _ T=>by{change Disjoint (pC D i) (pC D j);rw[X];intro S H hj;exact T ((mP.mp H).2.symm.trans (mP.mp hj).2)}),a0 rfl (λ j _=>((a0 rfl (λ S K=>by rw[(mP.mp K).2])).trans (by rw[am,xV,nsmul_eq_mul,mul_comm]):(∑ S∈(pC D) j,(-1:R)^S.card)=(-1:R)^j*(D.card.choose j:R))),show 2*r=(2*r-1)+1 by omega,bY D.card (2*r-1) (yP.mpr k),show (-1:R)^(2*r-1)=-1 by{rw[show 2*r-1=2*(r-1)+1 by omega,pow_succ,pow_mul];norm_num}];linarith [cN ((D.card-1).choose (2*r-1))]}]
lemma bH:(23/10:R) < log 11:=by
 have h1:exp 1 < (2.7182818286:R):=exp_one_lt_d9;have v:exp 23 < (11:R)^10 :=(by rw[show (23:R)=((23:ℕ):R)*1 by norm_num,exp_nat_mul];have hp:exp 1^23 < (2.7182818286:R)^23:=pow_lt_pow_left₀ h1 (zK 1).le (by norm_num);exact lt_trans hp (by norm_num));have y:(exp (23/10:R))^10 < (11:R)^10 :=(by rw[← exp_nat_mul];norm_num;exact lt_of_lt_of_eq v (by norm_num));have w:exp (23/10:R) < (11:R):=lt_of_pow_lt_pow_left₀ 10 (by norm_num) y;exact (lt_log_iff_exp_lt (by norm_num)).mpr w
lemma c0 {N:ℕ} (E:10^25<=N) {Q:FN} (u:∀ q∈Q,11<=q) (w:∏ q∈Q,q<=N^4):(Q.card:R)<=(18/10:R)*log N:=by
 have t:(0:R) < N :=(by exact_mod_cast (zD (by positivity) E));have v:11^Q.card<=N^4:=by
  calc 11^Q.card=∏ _q∈Q,11:=by simp
   _<=∏ q∈Q,q:=prod_le_prod' (λ q hq=>u q hq)
   _<=N^4:=w
 have y:(11:R)^Q.card<=(N:R)^4 :=(by exact_mod_cast v);have r:(Q.card:R)*log 11<=4*log N:=by
  calc (Q.card:R)*log 11=log ((11:R)^Q.card):=by rw[log_pow]
   _<=log ((N:R)^4):=gL (by positivity) y
   _=4*log N:=by rw[log_pow];norm_num
 have D:=bH;have s:(0:R)<=Q.card:=cN _;nlinarith
def U (x:R):R:=(1/3:R)*log ((11/10:R)*x+2)
def ao (j:ℕ):ℕ:=6*(j/2+1)+(if j%2=0 then 5 else 7)
lemma bp:StrictMono ao:=by
 intro i j D;dsimp[ao];rcases mod_two_eq_zero_or_one i with w | w <;>
  rcases mod_two_eq_zero_or_one j with y | y <;>
  simp[w,y] <;> omega
lemma bI {q:ℕ} (r:11<=q) (h2:¬ 2 ∣ q) (h3:¬ 3 ∣ q):∃ j:ℕ,ao j=q:=by
 have D:q%2=1 :=(by omega);have u:q%3=1\/q%3=2 :=(by omega);rcases u with u | u;{have t:q%6=1:=by{omega};have s:13<=q :=(by omega);have v:2<=q/6 :=(by omega);refine ⟨2*(q/6-2)+1,?_⟩;dsimp[ao];have y:(2*(q/6-2)+1)%2=1 :=(by omega);have w:(2*(q/6-2)+1)/2=q/6-2 :=(by omega);rw[y,w];simp;omega};{have t:q%6=5:=by{omega};have v:1<=q/6 :=(by omega);refine ⟨2*(q/6-1),?_⟩;dsimp[ao];have y:(2*(q/6-1))%2=0 :=(by omega);have w:(2*(q/6-1))/2=q/6-1 :=(by omega);rw[y,w];simp;omega}
lemma bd {N:ℕ} (E:10^25<=N) {Q:FN} (I:∀ q∈Q,q.Prime) (c:∀ q∈Q,11<=q) (D:∏ q∈Q,q<=N^4):∑ q∈Q,1/(q:R)<=U (log N):=by
 let y:=Q.orderIsoOfFin rfl;have s:∀ i:Fin Q.card,∃ j:ℕ,ao j=(y i).1:=λ i=>by{have F:=I _ (y i).2;have:=c _ (y i).2;exact bI this (λ h=>by{have:=(pq prime_two F).mp h;omega}) (λ h=>by{have:=(pq (by norm_num:Nat.Prime 3) F).mp h;omega})};have r:∀ i:Fin Q.card,ao i.val<=(y i).1:=λ i=>by{rcases i with ⟨A,B⟩;induction A with | zero=>{dsimp[ao];exact c _ (y ⟨0,B⟩).2} | succ A ih=>{have G:=Nat.lt_of_succ_lt B;obtain ⟨j,hj⟩:=s ⟨A+1,B⟩;have p:(y ⟨A,G⟩).1<(y ⟨A+1,B⟩).1:=y.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self A):(⟨A,G⟩:Fin Q.card)<⟨A+1,B⟩);rw[← hj] at p ⊢;exact bp.monotone (bp.lt_iff_lt.mp ((ih G).trans_lt p))}};have v:∑ q∈Q,1/(q:R)<=∑ j∈range Q.card,1/(ao j:R):=by{rw[(sum_bij (λ i _=>(y i).1) (λ i _=>(y i).2) (λ _ _ _ _ h=>y.injective (zO h)) (λ q hq=>⟨y.symm ⟨q,hq⟩,O _,congrArg Subtype.val (y.apply_symm_apply ⟨q,hq⟩)⟩) (λ _ _=>rfl)).symm,← Fin.sum_univ_eq_sum_range (λ j=>1/(ao j:R))];exact sL (λ i _=>b5 (nP (by{dsimp[ao];split_ifs <;> omega}:0<ao i.val)) (nR (r i)))};let t:=(Q.card+1)/2;have M:∑ j∈range Q.card,1/(ao j:R)<=∑ m∈range t,(2:R)/((6*(m+1)+5:ℕ):R):=
  (zY (Finset.range_mono (by omega:Q.card<=2*t)) (λ _ _ _=>by positivity:(∀ x∈range (2*t),x∉range Q.card->(0:R)<=1/(ao x:R)))).trans ((by{clear v r s;induction t with | zero=>simp | succ k ih=>{rw[Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih];ring}}:∑ j∈range (2*t),1/(ao j:R)=∑ m∈range t,(1/(ao (2*m):R)+1/(ao (2*m+1):R))) ▸ sL λ m _=>by{have K:ao (2*m)=6*(m+1)+5:=by{dsimp[ao];simp[Nat.mul_mod_right,Nat.mul_div_right _ (by omega:0<2)]};have J:ao (2*m+1)=6*(m+1)+7:=by{dsimp[ao];rw[show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega];simp};rw[K,J];have Y:=b5 (by positivity:(0:R)<((6*(m+1)+5:ℕ):R)) (nR (by omega:6*(m+1)+5<=6*(m+1)+7));have P:(2:R)/((6*(m+1)+5:ℕ):R)=(1:R)/((6*(m+1)+5:ℕ):R)+(1:R)/((6*(m+1)+5:ℕ):R):=by{ring};linarith})
 have T:∑ m∈range t,(2:R)/((6*(m+1)+5:ℕ):R)<=(1/3:R)*(log ((6*t+5:ℕ):R)-log 5):=
  (sL (λ m _=>(by{have ha:(0:R)<((6*(m+1)+5:ℕ):R):=by{positivity};have hb:(0:R)<((6*m+5:ℕ):R):=by{positivity};have f:1-(6:R)/((6*(m+1)+5:ℕ):R)<=exp (-((6:R)/((6*(m+1)+5:ℕ):R))):=by{have:=yD (-((6:R)/((6*(m+1)+5:ℕ):R)));linarith};rw[show 1-(6:R)/((6*(m+1)+5:ℕ):R)=((6*m+5:ℕ):R)/((6*(m+1)+5:ℕ):R) by{push_cast;field_simp;ring}] at f;have w:=log_le_iff_le_exp (yV hb ha) |>.mpr f;rw[log_div hb.ne' ha.ne'] at w;linarith [show (2:R)/((6*(m+1)+5:ℕ):R)=(1/3:R)*((6:R)/((6*(m+1)+5:ℕ):R)) by ring]}:(2:R)/((6*(m+1)+5:ℕ):R)<=(1/3:R)*(log ((6*(m+1)+5:ℕ):R)-log ((6*m+5:ℕ):R))))).trans_eq (by{rw[← zF];congr 1;induction t with | zero=>simp | succ k ih=>{rw[sum_range_succ,ih];push_cast;ring}})
 have H:(1/3:R)*(log ((6*t+5:ℕ):R)-log 5)<=U (log N):=by{dsimp[U];rw[(log_div (by positivity) (by norm_num)).symm];have L:=c0 E c D;have W:((6*t+5:ℕ):R)<=3*(Q.card:R)+8:=by{exact_mod_cast (by dsimp[t];omega:6*t+5<=3*Q.card+8)};have S:=zN E;exact z (gL (by positivity) (by{nlinarith}:(((6*t+5:ℕ):R)/5)<=(11/10:R)*log N+2)) (by norm_num)};exact v.trans (M.trans (T.trans H))
lemma aD (Q:FN) (f:ℕ->R) (F:∀ q∈Q,0<=f q) (j:ℕ):∑ S∈(pC Q) j,∏ q∈S,f q<=(∑ q∈Q,f q)^j/(fc j:R):=by
 rw[lD (nP (yM j)),mul_comm];induction j with
 | zero=>simp
 | succ j ih =>{let g:=(pC Q);have A:((fc (j+1)):R)*∑ S∈g (j+1),∏ q∈S,f q=(fc j:R)*∑ S∈g (j+1),((j+1:ℕ):R)*∏ q∈S,f q:=by{rw[xH,zF,zF];push_cast;exact a0 rfl (λ _ _=>by ring)};have t:∑ S∈g (j+1),((j+1:ℕ):R)*∏ q∈S,f q=∑ S∈g (j+1),∑ q∈S,f q*∏ r∈S.erase q,f r:=a0 rfl (λ S E=>by{rw[a0 rfl (λ q hq=>Finset.mul_prod_erase S f hq),am,(mP.mp E).2,nsmul_eq_mul]});have u:∑ S∈g (j+1),((j+1:ℕ):R)*∏ q∈S,f q=∑ q∈Q,f q*∑ T∈(pC (Q.erase q)) j,∏ r∈T,f r:=by{rw[t];simp_rw [zF];rw[Finset.sum_sigma',Finset.sum_sigma'];refine sum_bij (λ x _=>⟨x.2,x.1.erase x.2⟩) (λ x I=>?_) (λ x₁ I₁ x₂ I₂ heq=>?_) (λ y J=>?_) (λ _ _=>rfl);{rcases yQ.mp I with ⟨E,b⟩;rcases mP.mp E with ⟨G,o⟩;exact yQ.mpr ⟨G b,mP.mpr ⟨λ r Z=>let ⟨M,P⟩:=zo.mp Z;zo.mpr ⟨M,G P⟩,by{rw[yH b,o];omega}⟩⟩};{rcases yQ.mp I₁ with ⟨_,L⟩;rcases yQ.mp I₂ with ⟨_,K⟩;have i:x₁.2=x₂.2:=congrArg Sigma.fst heq;have B:x₁.1.erase x₁.2=x₂.1.erase x₂.2:=congrArg Sigma.snd heq;exact Sigma.ext (by rw[← yR L,← yR K,B,i]) (by simp[i])};{rcases yQ.mp J with ⟨H,D⟩;rcases mP.mp D with ⟨p,s⟩;have k:y.1∉y.2:=λ h=>(zo.mp (p h)).1 rfl;exact ⟨⟨insert y.1 y.2,y.1⟩,yQ.mpr ⟨mP.mpr ⟨Finset.insert_subset H (p.trans (xX _ _)),by rw[xW k,s]⟩,mem_insert_self _ _⟩,Sigma.ext rfl (by simp[Finset.erase_insert k])⟩}};have v:∑ q∈Q,f q*∑ T∈(pC (Q.erase q)) j,∏ r∈T,f r<=(∑ q∈Q,f q)*∑ T∈g j,∏ r∈T,f r:=by{rw[yW];exact sL (λ q hq=>z (zY (λ T D=>let ⟨p,z2⟩:=mP.mp D;mP.mpr ⟨p.trans (xX _ _),z2⟩) (λ T D _=>aB λ r Z=>F r ((mP.mp D).1 Z))) (F q hq))};rw[A,u];exact (z v (cN _)).trans (((by ring:(fc j:R)*((∑ q∈Q,f q)*∑ T∈g j,∏ r∈T,f r)=(∑ q∈Q,f q)*((fc j:R)*∑ T∈g j,∏ r∈T,f r)).trans_le (z ih (sum_nonneg F))).trans_eq (pow_succ' _ _).symm)}
lemma aZ {k:ℕ} {x:R} (t:(k:R)<=x) (j:ℕ):(k.choose j:R)<=x^j/(fc j:R):=by
 have y:(0:R) < (fc j:R) :=(by exact_mod_cast yM j);rw[lD y];have u:fc j*k.choose j=dF k j:=(Nat.descFactorial_eq_factorial_mul_choose k j).symm;have w:dF k j<=k^j:=Nat.descFactorial_le_pow k j;have v:(0:R)<=(k:R):=cN k
 calc (k.choose j:R)*(fc j:R)
  = ((fc j*k.choose j:ℕ):R):=by push_cast;ring
  _=((dF k j:ℕ):R):=by rw[u]
  _<=(k:R)^j:=by exact_mod_cast w
  _<=x^j:=pL v t j
lemma bj {m d:ℕ}:m^d*fc m<=(fc (m+d)):=by
 induction d with
 | zero=>simp
 | succ d ih =>
  rw[show m+(d+1)=(m+d)+1 by omega,xH,pow_succ]
  calc m^d*m*fc m
   = m*(m^d*fc m):=by ring
   _<=(m+d+1)*(fc (m+d)):=Nat.mul_le_mul (by omega) ih
lemma b0 {q:ℕ} (hq:11<=q):exp (-(11/10:R)/(q:R))<=1-1/(q:R):=by
 have y:(0:R) < q :=(by exact_mod_cast (by omega:0 < q));have r:(11:R)<=q :=(by exact_mod_cast hq);have s:1+(11/10:R)/(q:R)<=exp ((11/10:R)/(q:R)) :=(by simpa[add_comm] using yD ((11/10:R)/(q:R)));have u:exp (-(11/10:R)/(q:R))=(exp ((11/10:R)/(q:R)))⁻¹ :=(by rw[neg_div,exp_neg]);rw[u];have t:(exp ((11/10:R)/(q:R)))⁻¹<=(1+(11/10:R)/(q:R))⁻¹:=yO (by positivity) s;refine t.trans ?_;have v:(1+(11/10:R)/(q:R))⁻¹=(10*(q:R))/(10*(q:R)+11) :=(by field_simp);have w:1-1/(q:R)=((q:R)-1)/(q:R) :=(by field_simp);rw[v,w,yK (by positivity) y];nlinarith
lemma br (x:R) (E:57<=x):let r:=floor (3*U x)+2;let m:=2*r;2*(1/2:R)^m<=(741/100000:R)*exp (-(11/10:R)*U x):=by
 intro r m;have g:(1386/1000:R)<=U x:=by{dsimp[U];have D:=gL (by norm_num:(0:R)<64) (by linarith:(64:R)<=(11/10:R)*x+2);rw[show (64:R)=2^6 by norm_num,log_pow] at D;push_cast at D;linarith [log_two_gt_d9]};have k:6*U x+2<=(m:R):=by{have G:=lt_floor_add_one (3*U x);dsimp[m,r];push_cast;linarith};have i:=log_two_gt_d9;have b:2*exp (-(m:R)*log 2+(11/10:R)*U x)<=(741/100000:R):=by{have h1:=exp_le_exp.mpr (by nlinarith:-(m:R)*log 2+(11/10:R)*U x<=-(5624/1000:R));have F:exp (-(5624/1000:R))<=(1/270:R):=by{rw[exp_neg];have o:(2.7182818283:R)^5<=exp 5:=by{rw[show (5:R)=((5:ℕ):R)*1 by norm_num,exp_nat_mul];exact pL (by norm_num) exp_one_gt_d9.le 5};have e:(1078/1000:R)^8<=exp (624/1000:R):=by{have hp:=pL (by norm_num) (by linarith [yD (78/1000:R)]:(1078/1000:R)<=exp (78/1000:R)) 8;rw[← exp_nat_mul] at hp;exact hp.trans_eq (congrArg exp (by norm_num))};rw[show exp (5624/1000:R)=exp 5*exp (624/1000:R) by{rw[← exp_add];norm_num}];have A:(270:R)<=exp 5*exp (624/1000:R):=by{nlinarith [(by norm_num:(1484/10:R)<=(2.7182818283:R)^5),(by norm_num:(1820/1000:R)<=(1078/1000:R)^8),zK 5,zK (624/1000:R)]};rw[one_div,inv_le_comm₀ (zS (zK _) (zK _)) (by norm_num)];linarith};linarith};rw[(by{rw[show (1/2:R)=exp (-log 2) by{rw[exp_neg,exp_log (by norm_num)];norm_num},← exp_nat_mul];congr 1;ring}:(1/2:R)^m=exp (-(m:R)*log 2)),show exp (-(m:R)*log 2)=exp (-(m:R)*log 2+(11/10:R)*U x)*exp (-(11/10:R)*U x) by{rw[← exp_add];congr 1;ring}];nlinarith [zK (-(11/10:R)*U x)]
lemma bS (k n:ℕ) {d:R} (D:0<=d):(2.7182818283:R)^k*(1+d)^n<=exp ((k:R)+(n:R)*d):=by
 have w:=exp_one_gt_d9;have y:(2.7182818283:R)^k<=exp (k:R) :=(by rw[← mul_one (k:R),exp_nat_mul];exact pL (by norm_num) w.le k);have v:(1+d)^n<=exp ((n:R)*d):=by{have h1:1+d<=exp d :=(by linarith [yD d]);rw[exp_nat_mul];exact pL (by linarith) h1 n};rw[exp_add];exact mM y v (by positivity) (zK _).le
lemma a6 (y u:R) (E:0 < y) (k n:ℕ) {d:R} (D:0<=d) (w:y<=(2.7182818283:R)^k*(1+d)^n) (hu:(k:R)+(n:R)*d<=u):log y<=u:=((log_le_iff_le_exp E).mpr (w.trans (bS k n D))).trans hu
lemma q6 (x b:R) (k m:ℕ) (d:R) (D:0<x:=by norm_num) (h1:x<=(2718/1000:R)^k*(1+d)^m:=by norm_num) (h2:(k:R)+(m:R)*d<=b:=by norm_num) (h3:0<=d:=by norm_num):log x<=b:=a6 x b D k m h3 (h1.trans (V (pL (by norm_num) (by norm_num) k) (zi (by linarith) m))) h2
lemma xz {x:R} (E:0<=x):((2*(floor (3*U x)+2):ℕ):R)<=6*U x+4:=by
 have D:0<=U x:=zR (by norm_num) (log_nonneg (by linarith));have F:=Nat.floor_le (by positivity:0<=3*U x);push_cast;linarith
lemma xQ {x:R} (D:57<=x):6*U x+3<=(18/10:R)*x:=by
 have E:=xu (by linarith:(0:R)<=(11/10:R)*x+2);have F:sqrt ((11/10:R)*x+2)<=((11/10:R)*x+2)/8:=by{rw[sqrt_le_iff];exact ⟨by linarith,by nlinarith⟩};dsimp[U];linarith
lemma xG {x:R} {m:ℕ} (K F E I H J:R) (D:ℕ) (hx:K<=x) (hX:x<=F) (Q:57<=x) (hk:(m:R)<=6*U x+4) (hm2:m%2=0) (L:12<=m) (hU:log ((11/10:R)*F+2)<=3*E) (Z:log (48*(D:R))<=I) (S:log J<=H) (P:0<K:=by norm_num) (hM:6*E+4<(if D%2=0 then (D+2:ℕ) else (D+1:ℕ)):=by norm_num) (hR1:(18/10:R)*F<=11*J:=by norm_num) (W:I+((D-1:ℕ):R)*(1+H)<=K-11.7-(11/10:R)*E:=by norm_num):log (48*(m:R))+((m-1:ℕ):R)*(1+log ((18/10:R)*x/((m-1:ℕ):R)))<=x-log 105000-(11/10:R)*U x:=by
 have w:=nP (Nat.sub_pos_of_lt (zD (by norm_num:1<12) L));have v:(11:R)<=((m-1:ℕ):R):=nR (by omega:11<=m-1);have hU':U x<=E:=by{dsimp[U];have:=gL (by linarith:(0:R)<(11/10:R)*x+2) (by linarith:(11/10:R)*x+2<=(11/10:R)*F+2);linarith};have G:m<=D:=by{by_contra hlt;by_cases hp:D%2=0 <;>[{have S':((D+2:ℕ):R)<=(m:R):=nR (by omega);rw[if_pos hp] at hM;linarith};{have S':((D+1:ℕ):R)<=(m:R):=nR (by omega);rw[if_neg hp] at hM;linarith}]};have hmR:=nR G;have Y:=nR (by omega:m-1<=D-1);have hm0:(0:R) < (m:R):=nP (by omega);have Z':log (48*(m:R))<=I:=(gL (by linarith) (by linarith)).trans Z;have hR2:log ((18/10:R)*x/((m-1:ℕ):R))<=H:=((gL (yV (zS (by norm_num) (zD P hx)) w) ((dV w).mpr (by{have:0<=J:=by{linarith};nlinarith}))).trans S);have y:0<=1+log ((18/10:R)*x/((m-1:ℕ):R)):=by{have:=xQ Q;have p:((m-1:ℕ):R)=(m:R)-1:=by{rw[cast_sub (by omega:1<=m)];norm_num};have:=log_nonneg ((lD w).mpr (by linarith:1*((m-1:ℕ):R)<=(18/10:R)*x));linarith};have o:log 105000<=11.7:=q6 105000 11.7 11 5 0.14;have:0<=U x:=zR (by norm_num) (log_nonneg (by linarith));nlinarith
private noncomputable def bu_box : PLift (
  ∀ {N:ℕ} (_P:10^25<=N),
  let x:=log N;let r:=floor (3*U x)+2;let m:=2*r;48*(m:R)*(exp 1*((18/10:R)*x)/((m-1:ℕ):R))^(m-1)<=(2/1000:R)*((1/210:R)*(N:R)*exp (-(11/10:R)*U x))) :=
  ⟨fun {N} P => by
 intro x r m;have H:57<=x:=zN P;have k:=xz (by linarith:0<=x);have J:12<=m:=by{have h6:6*U x+2<=(m:R):=by{have y1:=lt_floor_add_one (3*U x);dsimp[m,r];push_cast;linarith};have y2:(1386/1000:R)<=U x:=by{dsimp[U];have I:=gL (by norm_num:(0:R)<64) (by linarith:(64:R)<=(11/10:R)*x+2);rw[show (64:R)=2^6 by norm_num,log_pow] at I;push_cast at I;linarith [log_two_gt_d9]};have:(10.3:R)<=(m:R):=by{linarith};have zs:11<=m:=by{by_contra M;have:(m:R)<=10:=by{exact_mod_cast Nat.lt_succ_iff.mp (lt_of_not_ge M)};linarith};dsimp[m] at zs ⊢;omega};have w0:0 < m-1:=by{dsimp[m,r];omega};have w:=nP w0;have v:(11:R)<=((m-1:ℕ):R):=by{exact_mod_cast (by dsimp[m,r] at J ⊢;omega:11<=m-1)};have G:=nP (zD (by positivity) P);rw[← exp_log (by positivity:0<48*(m:R)*(exp 1*((18/10:R)*x)/((m-1:ℕ):R))^(m-1)),← exp_log (by positivity:0<(2/1000:R)*((1/210:R)*(N:R)*exp (-(11/10:R)*U x)))];apply exp_le_exp.mpr;have s:log (48*(m:R)*(exp 1*((18/10:R)*x)/((m-1:ℕ):R))^(m-1))=log (48*(m:R))+((m-1:ℕ):R)*(1+log ((18/10:R)*x/((m-1:ℕ):R))):=by{rw[log_mul (by positivity) (by positivity),log_pow,show exp 1*((18/10:R)*x)/((m-1:ℕ):R)=exp 1*((18/10:R)*x/((m-1:ℕ):R)) by ring,log_mul (zK 1).ne' (by positivity),log_exp]};have t:log ((2/1000:R)*((1/210:R)*(N:R)*exp (-(11/10:R)*U x)))=x-log 105000-(11/10:R)*U x:=by{rw[show (2/1000:R)*((1/210:R)*(N:R)*exp (-(11/10:R)*U x))=(N:R)*(exp (-(11/10:R)*U x)/105000) by ring,log_mul G.ne' (by positivity),log_div (zK _).ne' (by norm_num),log_exp];dsimp[x];ring};rw[s,t];have D:m%2=0:=by{dsimp[m];omega};rcases le_or_gt x 62 with Z | Z <;> [exact xG 57 62 1.44 6.4 2.35 10.2 12 H Z H k D J (q6 ((11/10:R)*62+2) (3*1.44) 4 4 0.08) (q6 (48*12) 6.4 6 4 0.1) (q6 10.2 2.35 2 4 0.0875);skip];rcases le_or_gt x 78 with T | T <;> [exact xG 62 78 1.50 6.4 2.60 12.8 12 Z.le T H k D J (q6 ((11/10:R)*78+2) (3*1.50) 4 5 0.1) (q6 (48*12) 6.4 6 4 0.1) (q6 12.8 2.60 2 4 0.15);skip];rcases le_or_gt x 140 with A | A <;> [exact xG 78 140 1.70 6.55 3.20 23 14 T.le A H k D J (q6 ((11/10:R)*140+2) (3*1.70) 5 1 0.1) (q6 (48*14) 6.55 6 4 0.1375) (q6 23 3.20 3 2 0.1);skip];rcases le_or_gt x 300 with b | b <;> [exact xG 140 300 1.97 7 4 50 15 A.le b H k D J (q6 ((11/10:R)*300+2) (3*1.97) 5 4 0.225) ((gL (by norm_num) (by norm_num:(48*(15:ℕ):R)<=1000)).trans (q6 1000 7 7 0 0)) (q6 50 4 4 0 0);skip];have o:=q6 105000 11.7 11 5 0.14;have p:((m-1:ℕ):R)=(m:R)-1:=by{rw[cast_sub (by omega:1<=m)];norm_num};have y:0<=1+log ((18/10:R)*x/((m-1:ℕ):R)):=by{have:=xQ H;have z2:1<=(18/10:R)*x/((m-1:ℕ):R):=(lD w).mpr (by linarith);linarith [log_nonneg z2]};let u:=log (2*x);have z6:exp (63/10:R)<=600:=by{have y0:exp 6<=(2.7182818286:R)^6:=by{rw[show (6:R)=((6:ℕ):R)*1 by norm_num,exp_nat_mul];exact pL (zK 1).le exp_one_lt_d9.le 6};have W:exp (3/10:R)<=1/(7/10:R):=by{have y4:(7/10:R)<=exp (-(3/10:R)):=by{linarith [yD (-(3/10:R))]};rw[show exp (3/10:R)=(exp (-(3/10:R)))⁻¹ by{rw[exp_neg,inv_inv]},one_div];exact yO (by norm_num) y4};rw[show exp (63/10:R)=exp 6*exp (3/10:R) by{rw[← exp_add];norm_num}];have Y:(2.7182818286:R)^6<=404:=by{norm_num};nlinarith [zK 6,zK (3/10:R)]};have g:(63/10:R)<=u:=(Real.le_log_iff_exp_le (by positivity)).mpr (z6.trans (by linarith));have L:U x<=u/3:=by{dsimp[U,u];linarith [gL (by positivity) (by linarith:(11/10:R)*x+2<=2*x)]};have zp:((m-1:ℕ):R)<=2*u+3:=by{linarith only[k,p,L]};have zg:log ((18/10:R)*x/((m-1:ℕ):R))<=u:=gL (by positivity) ((dV w).mpr (by nlinarith only[v,b]));have i:log (48*(m:R))<=(1/10:R)*u+6.2:=by{have Q:=log_le_sub_one_of_pos (by positivity:(0:R)<48*(m:R)/1000);rw[log_div (by positivity) (by norm_num)] at Q;have F:=q6 1000 7 7 0 0;linarith only[Q,F,k,L]};have h:0<=u:=by{linarith only[g]};have K:=Real.sum_le_exp_of_nonneg h 7;rw[exp_log (by positivity),show ∑ j∈range 7,u^j/(fc j:R)=1+u+u^2/2+u^3/6+u^4/24+u^5/120+u^6/720 by{simp[sum_range_succ,Nat.factorial]}] at K;have E:∀ k:ℕ,(63/10:R)^k*u^2<=u^(k+2):=λ k=>by{induction k with | zero=>simp | succ k ih=>exact (by{rw[pow_succ'];ring}:(63/10:R)^(k+1)*u^2=(63/10:R)*((63/10:R)^k*u^2)).trans_le ((mM (by linarith only[g]) ih (by positivity) h).trans_eq (by rw[show k+1+2=(k+2)+1 by ring,pow_succ'];ring))};have S:25+(55/10:R)*u+2*u^2<=x:=by{have:=E 1;have:=E 2;have:=E 3;have:=E 4;nlinarith only[K,g,‹(63/10:R)^1*u^2<=u^(1+2)›,‹(63/10:R)^2*u^2<=u^(2+2)›,‹(63/10:R)^3*u^2<=u^(3+2)›,‹(63/10:R)^4*u^2<=u^(4+2)›,show (63/10:R)*u<=u^2 by nlinarith only[g,h]]};have B:((m-1:ℕ):R)*(1+log ((18/10:R)*x/((m-1:ℕ):R)))<=(2*u+3)*(1+u):=mM zp (by linarith only[zg]) y (by positivity);nlinarith only[o,L,i,B,S,g]⟩
lemma bu {N:ℕ} (P:10^25<=N) : let x:=log N;let r:=floor (3*U x)+2;let m:=2*r;48*(m:R)*(exp 1*((18/10:R)*x)/((m-1:ℕ):R))^(m-1)<=(2/1000:R)*((1/210:R)*(N:R)*exp (-(11/10:R)*U x)) := @bu_box.down N P
lemma bN {N:ℕ} (B:10^25<=N):let x:=log N;(zB N:R)<=(1545/100000:R)*((48/210:R)*(N:R)*exp (-(11/10:R)*U x)):=by
 intro x;have p:=zN B;have i:=(zV B).2;have u:exp ((11/10:R)*U x)<=sqrt ((11/10:R)*x+2):=by{have w:exp ((1/2:R)*log ((11/10:R)*x+2))=sqrt ((11/10:R)*x+2):=by{have y:=zZ.mpr (by linarith:(0:R)<(11/10:R)*x+2);rw[show (1/2:R)*log ((11/10:R)*x+2)=log (sqrt ((11/10:R)*x+2)) by{rw[show log ((11/10:R)*x+2)=log (sqrt ((11/10:R)*x+2)*sqrt ((11/10:R)*x+2)) by rw[mul_self_sqrt (by linarith)],log_mul y.ne' y.ne'];ring},exp_log y]};exact w ▸ exp_le_exp.mpr (by dsimp[U];linarith [log_nonneg (by linarith:(1:R)<=(11/10:R)*x+2)])};have v:210*sqrt ((11/10:R)*x+2)<=(29664/1000:R)*x:=le_of_sq_le_sq (by{have h:57*x<=x*x:=by{nlinarith only[p]};rw[mul_pow,sq_sqrt (by linarith)];linarith only[p,h]}) (by positivity);have j:210*sqrt ((11/10:R)*x+2)/(40*48*x)<=1545/100000:=by{rw[dV (by positivity)];linarith only[v]};have s:=(z u (by positivity:0<=(N:R)/(40*x))).trans ((by{field_simp}:(N:R)/(40*x)*sqrt ((11/10:R)*x+2)=(210*sqrt ((11/10:R)*x+2)/(40*48*x))*((48/210:R)*(N:R))).trans_le (V j (by positivity)));have k:(exp (-(11/10:R)*U x))⁻¹=exp ((11/10:R)*U x):=by{rw[← exp_neg];ring_nf};rw[← mul_le_mul_iff_right₀ (zK ((11/10:R)*U x))];have e:(1545/100000:R)*((48/210:R)*(N:R)*exp (-(11/10:R)*U x))*exp ((11/10:R)*U x)=(1545/100000:R)*((48/210:R)*(N:R)):=by{rw[mul_assoc,mul_assoc,← k,mul_inv_cancel₀ (zK _).ne',mul_one]};linarith only[V i (zK ((11/10:R)*U x)).le,s,e]
lemma x_ {N:ℕ} (E:10^25<=N) {Q:FN} (hp:∀ q∈Q,q.Prime) (D:∀ q∈Q,11<=q) (F:∏ q∈Q,q<=N^4):exp (-(11/10:R)*U (log N))<=∏ q∈Q,(1-1/(q:R)):=by
 have G:=bd E hp D F;have c:exp (-(11/10:R)*∑ q∈Q,1/(q:R))=∏ q∈Q,exp (-(11/10:R)/(q:R)):=by rw[zF,exp_sum];refine prod_congr rfl (λ q _=>by ring_nf)
 calc exp (-(11/10:R)*U (log N))<=exp (-(11/10:R)*∑ q∈Q,1/(q:R)):=exp_le_exp.mpr (by nlinarith)
  _=∏ q∈Q,exp (-(11/10:R)/(q:R)):=c
  _<=∏ q∈Q,(1-1/(q:R)):=yo (λ _ _=>(zK _).le) (λ q hq=>b0 (D q hq))
lemma w1 {N:ℕ} (D:10^25<=N) {Q:FN} (hp:∀ q∈Q,q.Prime) (E:∀ q∈Q,11<=q) (F:∏ q∈Q,q<=N^4):1/((N:R)/10^10)<=∏ q∈Q,(1-1/(q:R)):=by
 have H:=zN D;have J:0<=log ((11/10:R)*log N+2):=log_nonneg (by linarith);have h2:=exp_le_exp.mpr (show -log ((11/10:R)*log N+2)<=-(11/10:R)*U (log N) by dsimp[U];linarith);rw[exp_neg,exp_log (by linarith)] at h2;have I:=yT D;have K:=yG D;have G:1/((N:R)/10^10)<=((11/10:R)*log N+2)⁻¹:=by rw[one_div,inv_le_inv₀ (by positivity) (by positivity)];linarith
 exact G.trans (h2.trans (x_ D hp E F))
private noncomputable def aI_box : PLift (
  ∀ {N:ℕ} (_L:10^25<=N) {Q:FN} (_zy:∀ q∈Q,q.Prime) (_T:∀ q∈Q,11<=q) (_ze:∏ q∈Q,q<=N^4) (E:Bool) (M:zA) {u:FN} (_zd:u⊆J N E M) (_zx:u.card<=zB N) (_zm:M≠f3->u=∅),
  (975/1000:R)*(∏ q∈Q,(1-1/(q:R)))*(((J N E M \ u).card:R))<=(((J N E M \ u).filter (λ y=>∀ q∈Q,¬ q ∣ y)).card:R)) :=
  ⟨fun {N} L {Q} zy T ze E M {u} zd zx zm => by
 let p:=J N E M;let e:=p \ u;let x:=log N;let r:=floor (3*U x)+2;let m:=2*r;let F:=Q.powerset.filter (λ S=>S.card<=2*r-1);let w:R:=(Y M:R)/210*(N:R);let P:FN->ℕ:=λ S=>∏ q∈S,q;let v:R:=∏ q∈Q,(1-1/(q:R));let I:FN->R:=λ S=>((p.filter (λ y=>P S ∣ y)).card:R);let g0:=p.filter (λ y=>∀ q∈Q,¬ q ∣ y);let g1:=e.filter (λ y=>∀ q∈Q,¬ q ∣ y);have x7:=zN L;have H:0<=U x:=zR (by norm_num) (log_nonneg (by linarith));have o:=x_ L zy T ze;have zj:(g0.card:R)<=(g1.card:R)+(u.card:R):=by{exact_mod_cast (C (λ y hy=>by{rcases l.mp hy with ⟨xr,xf⟩;by_cases x6:y∈u <;>[exact mem_union_right _ x6;exact mem_union_left _ (l.mpr ⟨a7.mpr ⟨xr,x6⟩,xf⟩)]})).trans (yJ _ _)};have z6:∑ S∈F,(-1:R)^S.card*I S<=(g0.card:R):=by{rw[show (g0.card:R)=∑ y∈p,(if ∀ q∈Q,¬ q ∣ y then (1:R) else 0) by{rw[Finset.sum_boole,yI]},show ∑ S∈F,(-1:R)^S.card*I S=∑ y∈p,∑ S∈F,(-1:R)^S.card*(if P S ∣ y then 1 else 0) by{rw[yE];exact a0 rfl (λ S _=>by{dsimp[I];rw[yI,cast_sum,zF];exact a0 rfl (λ y _=>by split_ifs <;> simp)})}];exact sL (λ y _=>bt Q zy y r (by dsimp[r];omega))};have ye:∀ S∈F,|I S-w/(P S:R)|<=48:=λ S W=>by{have hQ:=aq.mp (l.mp W).1;exact (ai N (P S) (prod_pos λ q hq=>zD (by norm_num) (T q (hQ hq))) (xZ (λ q hq=>zy q (hQ hq)) (λ q hq=>T q (hQ hq))) E M).trans (nR (ax M))};have z4:v-∑ S∈F,(-1:R)^S.card/(P S:R)<=2*(1/2:R)^m:=by{have z0:v=∑ S∈Q.powerset,(-1:R)^S.card/(P S:R):=by{rw[show v=∏ q∈Q,(1+(-1/(q:R))) by{refine prod_congr rfl (λ _ _=>by ring)},yi];exact a0 rfl (λ S _=>by{dsimp[P];rw[yZ,prod_const,xL]})};let B:=Q.powerset.filter (λ S=>m<=S.card);have y3:Q.powerset=F∪B:=by{ext S;simp only[aq,mU,l,F,B];exact ⟨λ h=>by{by_cases xt:S.card<=2*r-1 <;>[exact Or.inl ⟨h,xt⟩;exact Or.inr ⟨h,by omega⟩]},λ h=>h.elim (·.1) (·.1)⟩};have yw:Disjoint F B:=by{rw[X];intro S c h2;have:=(l.mp c).2;have:=(l.mp h2).2;omega};rw[z0,y3,Finset.sum_union yw,add_sub_cancel_left];have hS1:∑ S∈B,(-1:R)^S.card/(P S:R)<=∑ S∈B,∏ q∈S,1/(q:R):=(sL λ S _=>le_abs_self _).trans_eq (a0 rfl λ S _=>by{dsimp[P];rw[abs_div,abs_pow,abs_neg,abs_one,one_pow,xL,abs_of_nonneg (aB λ _ _=>cN _),yZ,Finset.prod_const_one]});have hS2:∑ S∈B,∏ q∈S,1/(q:R)<=∑ j∈Ico m (Q.card+1),∑ S∈(pC Q) j,∏ q∈S,1/(q:R):=(zY (λ S W=>by{let ⟨hP,w0⟩:=l.mp W;rw[aq] at hP;exact ab.mpr ⟨S.card,mem_Ico.mpr ⟨w0,Nat.lt_succ_of_le (C hP)⟩,mP.mpr ⟨hP,rfl⟩⟩}) λ _ _ _=>by positivity).trans_eq (sum_biUnion λ i _ j _ yp=>by{change Disjoint (pC Q i) (pC Q j);rw[X];intro S c h2;exact yp ((mP.mp c).2.symm.trans (mP.mp h2).2)});have hS3:∑ j∈Ico m (Q.card+1),∑ S∈(pC Q) j,∏ q∈S,1/(q:R)<=∑ j∈Ico m (Q.card+1),(U x)^j/(fc j:R):=sL λ j _=>(aD Q (λ q=>1/(q:R)) (λ _ _=>by positivity) j).trans (dR (pL (wE λ _ _=>by positivity) (bd L zy T ze) j) (cN _));have hS4:∑ j∈Ico m (Q.card+1),(U x)^j/(fc j:R)<=∑ j∈Ico m (Q.card+1),(1/2:R)^m*(1/6:R)^(j-m):=sL λ j hj=>by{let d:=j-m;rw[(Nat.add_sub_cancel' (mem_Ico.mp hj).1).symm,Nat.add_sub_cancel_left];have h6S:U x<=(m:R)/6:=by{have:=lt_floor_add_one (3*U x);have:(r:R)=((floor (3*U x):ℕ):R)+2:=by{dsimp[r];push_cast;ring};have:(m:R)=2*(r:R):=by{dsimp[m];push_cast;ring};linarith};have zb:=nP (by{dsimp[m,r];omega}:0 < m);have y6:(U x)^m/(fc m:R)<=(1/2:R)^m:=(xY H (by dsimp[m,r];omega)).trans (pL (by positivity) (by have:=Real.exp_one_lt_three;rw[dV zb];nlinarith) m);have y7:(U x)^d/((m:R)^d)<=(1/6:R)^d:=by{rw[← div_pow];exact pL (xJ H zb.le) ((dV zb).mpr (by linarith)) d};exact (dL (zi H _) (by positivity) (by exact_mod_cast bj (m:=m) (d:=d):(m^d*fc m:R)<=((fc (m+d)):R))).trans ((by{rw[pow_add];field_simp}:((U x)^m/(fc m:R))*((U x)^d/(m:R)^d)=(U x)^(m+d)/((m:R)^d*(fc m:R))) ▸ mM y6 y7 (xJ (zi H d) (zi zb.le d)) (zi (by norm_num) m))};have yu:∀ K:ℕ,∑ d∈range K,(1/6:R)^d<=2-2*(1/6:R)^K:=λ K=>by{induction K with | zero=>simp | succ k ihk=>{rw[sum_range_succ,pow_succ];linarith only[ihk,zi (by norm_num:(0:R)<=1/6) k]}};have yk:∑ j∈Ico m (Q.card+1),(1/6:R)^(j-m)<=2:=by{rw[show ∑ j∈Ico m (Q.card+1),(1/6:R)^(j-m)=∑ d∈range (Q.card+1-m),(1/6:R)^d from sum_bij (λ j _=>j-m) (λ j hj=>by{simp only[mem_Ico] at hj;exact ae.mpr (by omega)}) (λ j₁ hj₁ j₂ hj₂ _=>by{simp only[mem_Ico] at hj₁ hj₂;omega}) (λ d hd=>by{simp only[ae] at hd;exact ⟨m+d,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩}) (λ _ _=>rfl)];linarith only[yu (Q.card+1-m),zi (by norm_num:(0:R)<=1/6) (Q.card+1-m)]};exact hS1.trans (hS2.trans (hS3.trans (hS4.trans (by rw[← zF];nlinarith [zi (by norm_num:(0:R)<=1/2) m]))))};have D:∑ _S∈F,(48:R)<=48*(m:R)*(exp 1*((18/10:R)*x)/((m-1:ℕ):R))^(m-1):=by{let s:=(18/10:R)*x;have zq:F=(range m).biUnion (λ j=>(pC Q) j):=by{dsimp[F];ext S;simp only[l,aq,ab,ae,mP];exact ⟨λ ⟨hP,w4⟩=>⟨S.card,by omega,hP,rfl⟩,λ ⟨j,hj,hP,hj2⟩=>⟨hP,by{rw[hj2];omega}⟩⟩};rw[am,nsmul_eq_mul,zq,yF (λ i _ j _ yp=>by{change Disjoint (pC Q i) (pC Q j);rw[X];intro S c h2;exact yp ((mP.mp c).2.symm.trans (mP.mp h2).2)})];simp only[xV];have zr:((m-1:ℕ):R)<=s:=by{have yr:=xz (by linarith:0<=x);have:=xQ x7;have:((m-1:ℕ):R)=(m:R)-1:=by{rw[cast_sub (by dsimp[m,r];omega)];norm_num};dsimp[r,m,s] at yr ⊢;linarith};have zg:∀ j∈range m,(Q.card.choose j:R)<=(exp 1*s/((m-1:ℕ):R))^(m-1):=λ j hj=>by{have:=ae.mp hj;have ya:0<s:=by{dsimp[s];linarith};exact (aZ (c0 L T ze) j).trans ((wF ya (by dsimp[m,r] at *;omega) zr).trans (xY ya.le (by dsimp[m,r];omega)))};rw[show ((∑ x∈range m,Q.card.choose x:ℕ):R)*48=48*∑ j∈range m,(Q.card.choose j:R) by{push_cast;ring}];exact (z (sL zg) (by norm_num)).trans_eq (by rw[am,card_range,nsmul_eq_mul];ring)};have z5:w*∑ S∈F,(-1:R)^S.card/(P S:R)-∑ _S∈F,(48:R)<=(g0.card:R):=by{have yx:=sL λ S W=>((by ring:w*((-1:R)^S.card/(P S:R))-(-1:R)^S.card*I S=(-1:R)^S.card*(w/(P S:R)-I S)).trans_le (le_abs_self _)).trans ((by{rw[abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_sub_comm]}:|(-1:R)^S.card*(w/(P S:R)-I S)|=|I S-w/(P S:R)|).trans_le (ye S W));rw[zU,← zF] at yx;linarith [z6]};have g:(1/210:R)*(N:R)<=w:=by{have:(1:R)<=(Y M:R):=by{exact_mod_cast aL M};dsimp[w];gcongr};have G:(p.card:R)<=w+48:=by{have:=(yB.mp (xF N E M)).2;dsimp[w,p] at *;linarith only[this]};have f:(e.card:R)+(u.card:R)=(p.card:R):=by{exact_mod_cast (by{rw[cS zd];exact sub_add_cancel (C zd)}:(p \ u).card+u.card=p.card)};let t:R:=exp (-(11/10:R)*U x);have z2:=zK (-(11/10:R)*U x);have z9:=zD z2 o;have za:v<=1:=Finset.prod_le_one (λ q hq=>by{have:=T q hq;have z1:=nP (by omega:0<q);rw[yA,div_le_one z1];exact_mod_cast (by omega:1<=q)}) (λ q _=>by linarith [af (by norm_num:(0:R)<=1) (cN q)]);have Z:(48:R)<=(1/100000:R)*(w*v):=by{have zh:=(by{field_simp}:(1/210:R)*10^10=(1/210:R)*(N:R)*(1/((N:R)/10^10))).trans_le (mM g (w1 L zy T ze) (by positivity) (by positivity));linarith only[zh,show (48:R)<=(1/100000:R)*((1/210:R)*10^10) by norm_num]};have b:w*(v-(741/100000:R)*t)-(2/1000:R)*((1/210:R)*(N:R)*t)-(u.card:R)<=(g1.card:R):=by{have A:=br x x7;dsimp[r,m,x] at A;have c:=z (by linarith [z4,A]:v-(741/100000:R)*t<=∑ S∈F,(-1:R)^S.card/(P S:R)) (by positivity:0<=w);have Fb:=bu L;have h3:∑ _S∈F,(48:R)<=(2/1000:R)*((1/210:R)*(N:R)*t):=by{dsimp[x,r,m] at Fb;exact D.trans Fb};linarith only[c,h3,z5,zj]};have yz:(u.card:R)<=(1545/100000:R)*(w*t):=by{by_cases xl:M=f3 <;>[{subst xl;have yy:(Y f3:R)=48:=by{norm_num [Y]};have hw:=bN L;have xh:w=(48/210:R)*(N:R):=by{dsimp[w];rw[yy]};dsimp[x,t] at hw ⊢;rw[← xh] at hw;exact (nR zx).trans hw};{rw[zm xl,card_empty,cast_zero];positivity}]};have h0:(e.card:R)<=w+48-(u.card:R):=by{linarith only[G,f]};have xa:(u.card:R)-(975/1000:R)*v*(u.card:R)<=(u.card:R):=by{have:0<=(975/1000:R)*v*(u.card:R):=by{positivity};linarith only[this]};have x3:=z o (by positivity:0<=w);have x1:=mM g o z2.le (by positivity);have y0:=z h0 (by positivity:0<=(975/1000:R)*v);exact (by{nlinarith only[y0,xa,z9,za,Z,yz,x3,x1]}:(975/1000:R)*v*(e.card:R)<=w*(v-(741/100000:R)*t)-(2/1000:R)*((1/210:R)*(N:R)*t)-(u.card:R)).trans b⟩
lemma aI {N:ℕ} (L:10^25<=N) {Q:FN} (zy:∀ q∈Q,q.Prime) (T:∀ q∈Q,11<=q) (ze:∏ q∈Q,q<=N^4) (E:Bool) (M:zA) {u:FN} (zd:u⊆J N E M) (zx:u.card<=zB N) (zm:M≠f3->u=∅) : (975/1000:R)*(∏ q∈Q,(1-1/(q:R)))*(((J N E M \ u).card:R))<=(((J N E M \ u).filter (λ y=>∀ q∈Q,¬ q ∣ y)).card:R) := @aI_box.down N L Q zy T ze E M u zd zx zm
def W (q:ℕ):R:=(1-1/(q:R))⁻¹^16-1
def ah (x:ℕ):R:=∏ q∈pF (x),(1-1/(q:R))⁻¹^16
lemma a9 {q:ℕ} (hq:2<=q):0<=W q:=by
 dsimp[W];have y:(0:R) < q :=(by exact_mod_cast (by omega:0 < q));have h1:1-1/(q:R)<=1 :=(by linarith [af (by norm_num:(0:R)<=1) y.le]);have D:0 < 1-1/(q:R):=by{have:(2:R)<=q :=(by exact_mod_cast hq);rw[sub_pos,div_lt_one y];linarith};have w:1<=(1-1/(q:R))⁻¹:=(one_le_inv₀ D).mpr h1;linarith [one_le_pow₀ w (n:=16)]
lemma bv {q:ℕ} (hq:11<=q):W q<=4:=by
 dsimp[W];have y:(11:R)<=q :=(by exact_mod_cast hq);have v:(0:R) < q :=(by linarith);have D:(10/11:R)<=1-1/(q:R) :=(by have:1/(q:R)<=1/11:=b5 (by norm_num) y;linarith);have w:(1-1/(q:R))⁻¹<=11/10 :=(by rw[inv_le_comm₀ (by linarith) (by norm_num)];linarith);have u:=pL (inv_nonneg.mpr (by linarith)) w 16;linarith [show (11/10:R)^16<=5 by norm_num]
lemma bC {q:ℕ} (hq:23<=q):W q<=3/2:=by
 dsimp[W];have y:(23:R)<=q :=(by exact_mod_cast hq);have D:(22/23:R)<=1-1/(q:R) :=(by have:1/(q:R)<=1/23:=b5 (by norm_num) y;linarith);have w:(1-1/(q:R))⁻¹<=23/22 :=(by rw[inv_le_comm₀ (by linarith) (by norm_num)];linarith);have v:=pL (inv_nonneg.mpr (by linarith)) w 16;linarith [show (23/22:R)^16<=5/2 by norm_num]
lemma aJ {q:ℕ} (hq:101<=q):W q<=20/(q:R):=by
 dsimp[W];have r:(101:R)<=q :=(by exact_mod_cast hq);have y:(0:R) < q :=(by linarith);have t:=one_add_mul_le_pow (a:=-(1/(q:R)))
  (by have:1/(q:R)<=1:=by rw[div_le_one y];linarith
      linarith) 16
 have w:1-16*(1/(q:R))<=(1-1/(q:R))^16:=by{push_cast at t;have D:(1:R)+(16:R)*-(1/(q:R))=1-16*(1/(q:R)) :=(by ring);have E:(1:R)+-(1/(q:R))=1-1/(q:R) :=(by ring);rwa[D,E] at t};have j:(85/101:R)<=1-16*(1/(q:R)) :=(by have:1/(q:R)<=1/101:=b5 (by norm_num) r;linarith);have v:(85/101:R)<=(1-1/(q:R))^16:=j.trans w;have u:(1-1/(q:R))⁻¹^16-1=(1-(1-1/(q:R))^16)/(1-1/(q:R))^16:=by{have s:0 < (1-1/(q:R))^16 :=(by linarith);rw[sub_div,div_self s.ne',inv_pow,inv_eq_one_div]};rw[u,dV (by linarith)];have p:1-(1-1/(q:R))^16<=16/(q:R):=by{have k:16*(1/(q:R))=16/(q:R) :=(by ring);linarith only[w,k]};have o:16/(q:R)<=20/(q:R)*(85/101:R) :=(by rw[show 20/(q:R)*(85/101:R)=(20*(85/101:R))/(q:R) by ring];exact dR (by norm_num) y.le);exact p.trans (o.trans (z v (by positivity)))
abbrev P1:FN:={11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}
def zT:List (ℕ × ℕ):=[(97,1002),(89,1003),(83,1003),(79,1003),(73,1004),(71,1004),(67,1005),(61,1005),(59,1006),(53,1007),(47,1009),(43,1011),(41,1012),(37,1015),(31,1023),(29,1026),(23,1046),(19,1073),(17,1097),(13,1200),(11,1327)]
private def wU_box : PLift (zT.all (λ p=>decide (2<=p.1/\1000<=p.2/\p.1^16*1000<=(1000+p.1*(p.2-1000))*(p.1-1)^16))=true) := ⟨by decide +kernel⟩
lemma wU:zT.all (λ p=>decide (2<=p.1/\1000<=p.2/\p.1^16*1000<=(1000+p.1*(p.2-1000))*(p.1-1)^16))=true:=wU_box.down
private def wV_box : PLift ((zT.map Prod.fst).Nodup) := ⟨by decide +kernel⟩
lemma wV:(zT.map Prod.fst).Nodup:=wV_box.down
private def wW_box : PLift (P1=(zT.map Prod.fst).toFinset) := ⟨by decide +kernel⟩
lemma wW:P1=(zT.map Prod.fst).toFinset:=wW_box.down
private def wX_box : PLift ((zT.map Prod.snd).prod*100<=225*1000^zT.length) := ⟨by decide +kernel⟩
lemma wX:(zT.map Prod.snd).prod*100<=225*1000^zT.length:=wX_box.down
lemma wY {q u:ℕ} (hq:2<=q) (hu:1000<=u) (h:q^16*1000<=(1000+q*(u-1000))*(q-1)^16):1+W q/(q:R)<=(u:R)/1000:=by
 have E:(0:R)<q:=nP (by omega);have F:(0:R)<(q:R)-1:=by have:(2:R)<=q:=nR hq;linarith
 have r:1-1/(q:R)=((q:R)-1)/(q:R):=by{field_simp};dsimp[W];rw[r,inv_div,div_pow,show 1+((q:R)^16/((q:R)-1)^16-1)/(q:R)=1+((q:R)^16-((q:R)-1)^16)/((q:R)*((q:R)-1)^16) by field_simp,← yA];have G:((q:R)^16*1000)<=(1000+(q:R)*((u:R)-1000))*((q:R)-1)^16:=by{have D:((q^16*1000:ℕ):R)<=(((1000+q*(u-1000))*(q-1)^16:ℕ):R):=nR h;push_cast [Nat.cast_sub (by omega:1<=q),Nat.cast_sub hu] at D;exact D};have o:(u:R)/1000-(1+((q:R)^16-((q:R)-1)^16)/((q:R)*((q:R)-1)^16))=((1000+(q:R)*((u:R)-1000))*((q:R)-1)^16-(q:R)^16*1000)/(1000*((q:R)*((q:R)-1)^16)):=by field_simp;ring
 rw[o];exact af (by linarith) (by positivity)
lemma wZ (L:List (ℕ × ℕ)) (ha:∀ p∈L,0<=1+W p.1/(p.1:R)/\1+W p.1/(p.1:R)<=(p.2:R)/1000):(L.map (λ p=>1+W p.1/(p.1:R))).prod<=(L.map (λ p=>(p.2:R)/1000)).prod:=by
 induction L with
 | nil=>simp
 | cons p L ih=>{have hp:=ha p (List.mem_cons_self);simp only[List.map_cons,List.prod_cons];exact mM hp.2 (ih (λ q hq=>ha q (List.mem_cons_of_mem _ hq))) (List.prod_nonneg (λ x D=>by rcases List.mem_map.mp D with ⟨q,hq,rfl⟩;exact (ha q (List.mem_cons_of_mem _ hq)).1)) (by positivity)}
lemma wa (L:List (ℕ × ℕ)):(L.map (λ p=>(p.2:R)/1000)).prod=((L.map Prod.snd).prod:R)/1000^L.length:=by
 induction L with
 | nil=>simp
 | cons p L ih=>simp only[List.map_cons,List.prod_cons,List.length_cons,Nat.cast_mul,pow_succ'];rw[ih];ring
lemma bO:∏ q∈P1,(1+W q/(q:R))<=(225/100:R):=by
 rw[wW,List.prod_toFinset _ wV,List.map_map];have ha:∀ p∈zT,0<=1+W p.1/(p.1:R)/\1+W p.1/(p.1:R)<=(p.2:R)/1000:=λ p hp=>by{have D:=List.all_eq_true.mp wU p hp;simp only[decide_eq_true_eq] at D;exact ⟨by linarith [a9 D.1,af (a9 D.1) (cN p.1)],wY D.1 D.2.1 D.2.2⟩};have F:((zT.map Prod.snd).prod:R)*100<=225*1000^zT.length:=by{exact_mod_cast wX};have E:(0:R)<1000^zT.length:=by{positivity};exact (wZ zT ha).trans ((wa zT) ▸ (dV E).mpr (by linarith [show (225/100:R)*1000^zT.length*100=225*1000^zT.length by ring]))
lemma bm (K:ℕ):∑ k∈Icc 50 K,(1:R)/((2*k+1:ℕ):R)^2<=1/198:=by
 by_cases hK:K < 50;{have y:Icc 50 K=∅:=Icc_eq_empty (by omega);rw[y,sum_empty];norm_num};have u:∀ n:ℕ,∑ k∈Icc 50 (49+n),(1:R)/((2*k+1:ℕ):R)^2 <=
  1/198-1/((4*(49+n)+2:ℕ):R):=by
  intro n;induction n with
  | zero =>{have y:Icc 50 (49+0)=∅:=Icc_eq_empty (by omega);rw[y,sum_empty];norm_num}
  | succ m ihm =>
   have w:Icc 50 (49+(m+1))=insert (49+(m+1)) (Icc 50 (49+m)) :=(by ext k;simp only[ag,mI];omega);have s:(49+(m+1))∉Icc 50 (49+m) :=(by simp only[ag];omega);rw[w,sum_insert s];have v:(1:R)/((2*(49+(m+1))+1:ℕ):R)^2 <=
    1/((4*(49+m)+2:ℕ):R)-1/((4*(49+(m+1))+2:ℕ):R):=by
    have p:(0:R) < ((4*(49+m)+2:ℕ):R) :=(by positivity);have r:(0:R) < ((4*(49+(m+1))+2:ℕ):R) :=(by positivity);have hc:(0:R) < ((2*(49+(m+1))+1:ℕ):R)^2 :=(by positivity);rw[div_sub_div _ _ p.ne' r.ne',yK hc (zS p r)];push_cast;nlinarith only
   linarith only[ihm,v]
 rcases Nat.exists_eq_add_of_le (by omega:49<=K) with ⟨n,rfl⟩;have h1:=u n;have t:(0:R)<=1/((4*(49+n)+2:ℕ):R) :=(by positivity);linarith only[h1,t]
lemma aK (K:ℕ):∑ k∈Icc 50 K,(1:R)/(((2*k+1:ℕ):R)*sqrt ((2*k+1:ℕ):R))<=1/9:=by
 by_cases hK:K<50 <;>[{rw[Icc_eq_empty (by omega),sum_empty];norm_num};skip];have t:∀ n:ℕ,∑ k∈Icc 50 (49+n),(1:R)/(((2*k+1:ℕ):R)*sqrt ((2*k+1:ℕ):R))<=1/sqrt 99-1/sqrt ((2*(49+n)+1:ℕ):R):=λ n=>by
  induction n with
  | zero=>{rw[Icc_eq_empty (by omega),sum_empty];norm_num}
  | succ m ihm=>{rw[show Icc 50 (49+(m+1))=insert (49+(m+1)) (Icc 50 (49+m)) by{ext k;simp only[ag,mI];omega},sum_insert (by simp only[ag];omega)];let a:=sqrt ((2*(49+m)+1:ℕ):R);let b:=sqrt ((2*(49+(m+1))+1:ℕ):R);have g:=zZ.mpr (by positivity:(0:R)<(2*(49+m)+1:ℕ));have h:=zZ.mpr (by positivity:(0:R)<(2*(49+(m+1))+1:ℕ));have i:b^2=((2*(49+(m+1))+1:ℕ):R):=sq_sqrt (by positivity);have f:a<=b:=sqrt_le_sqrt (by push_cast;linarith);have w:a<=b^2*(b-a):=le_of_mul_le_mul_right ((by nlinarith only[g,h,f]:a*(b+a)<=2*b^2).trans_eq ((by ring:(b^2*(b-a))*(b+a)=b^2*(b^2-a^2)).trans (by rw[i,sq_sqrt (by positivity)];push_cast;ring)).symm) (by linarith only[g,h]);have u:(1:R)/(((2*(49+(m+1))+1:ℕ):R)*b)<=1/a-1/b:=by{rw[← i,div_sub_div _ _ g.ne' h.ne',yK (by positivity) (zS g h)];nlinarith only[w,g,h]};linarith only[ihm,u]}
 rcases Nat.exists_eq_add_of_le (by omega:49<=K) with ⟨n,rfl⟩;linarith only[t n,b5 (by norm_num:(0:R)<9) (le_sqrt_of_sq_le (by norm_num:(9:R)^2<=99)),(by positivity:(0:R)<=1/sqrt ((2*(49+n)+1:ℕ):R))]
lemma bk {q:ℕ} (hq:q.Prime) (D:11<=q):q<=97\/101<=q:=by
 by_contra h;push Not at h;have F:q<=100 :=(by omega);have E:97 < q:=h.1;interval_cases q <;> norm_num at hq
lemma aP {q:ℕ} (w:q.Prime) (u:11<=q) (v:q<=97):q∈P1:=by
 have h2:q%2≠0:=λ h=>by{have:=(pq prime_two w).mp (dvd_of_mod_eq_zero h);omega};have h3:q%3≠0:=λ h=>by{have:=(pq (by norm_num) w).mp (dvd_of_mod_eq_zero h);omega};have D:q%5≠0:=λ h=>by{have:=(pq (by norm_num) w).mp (dvd_of_mod_eq_zero h);omega};have E:q%7≠0:=λ h=>by{have:=(pq (by norm_num) w).mp (dvd_of_mod_eq_zero h);omega};have y:∀ x∈Icc 11 97,x%2≠0->x%3≠0->x%5≠0->x%7≠0 ->
  x∈P1:=by
  decide +kernel
 exact y q (ag.mpr ⟨u,v⟩) h2 h3 D E
lemma av {q:ℕ} (hq:q.Prime) (w:101<=q):2*((q-1)/2)+1=q/\50<=(q-1)/2:=by
 have y:q≠2 :=(by omega);rcases hq.odd_of_ne_two y with ⟨k,hk⟩;omega
lemma b4 (u:FN) (N:ℕ) (y:∀ q∈u,q.Prime/\101<=q/\q<=N) (f:ℕ->R) (j:∀ k,0<=f k):∑ q∈u,f q<=∑ k∈Icc 50 N,f (2*k+1):=by
 let p:=u.image (λ q=>(q-1)/2);have r:p⊆Icc 50 N:=by{intro k hk;rcases aH.mp hk with ⟨q,e,rfl⟩;rcases y q e with ⟨hp,g,D⟩;have o:=(av hp g).2;exact ag.mpr ⟨o,by omega⟩};have h:Set.InjOn (λ q=>(q-1)/2) u :=(by intro s v t w i;have h1:=(av (y s v).1 (y s v).2.1).1;have h2:=(av (y t w).1 (y t w).2.1).1;dsimp at i;omega);have i:∑ q∈u,f q=∑ k∈p,f (2*k+1) :=(by rw[Finset.sum_image (λ s v t w he=>h v w he)];refine a0 rfl (λ q e=>?_);rw[(av (y q e).1 (y q e).2.1).1]);rw[i];exact zY r (λ k _ _=>j _)
lemma w2 (N:ℕ) (g:ℕ->R) (D:∀ q,0<=g q) (E:∀ q,101<=q->0<g q):∏ q∈((Icc 11 N).filter Nat.Prime).filter (101<=·),(1+W q/g q)<=exp (20*∑ k∈Icc 50 N,(1:R)/((2*k+1:ℕ)*g (2*k+1))):=by
 let y:=((Icc 11 N).filter Nat.Prime).filter (101<=·);have h1:∏ q∈y,(1+W q/g q)<=exp (20*∑ q∈y,1/((q:R)*g q)):=(yo (λ q hq=>by have:=(l.mp hq).2;linarith [a9 (by omega:2<=q),af (a9 (by omega:2<=q)) (D q)]) (λ q hq=>(by{have w:=(l.mp hq).2;have:W q/g q<=20/((q:R)*g q):=by{rw[← div_div];exact dR (aJ w) (E q w).le};linarith [yD (20/((q:R)*g q))]}:1+W q/g q<=exp (20/((q:R)*g q))))).trans_eq (by rw[← exp_sum];congr 1;rw[zF];exact a0 rfl λ q _=>by ring);have t:∑ q∈y,1/((q:R)*g q)<=∑ k∈Icc 50 N,(1:R)/((2*k+1:ℕ)*g (2*k+1)):=b4 y N (λ q hq=>let ⟨hP,w⟩:=l.mp hq;let ⟨c,j⟩:=l.mp hP;⟨j,w,(ag.mp c).2⟩) (λ k=>1/((k:R)*g k)) (λ k=>xJ zero_le_one (zR (cN k) (D k)));exact h1.trans (exp_le_exp.mpr (by linarith))
lemma w6 {s t:FN} {f:ℕ->R} {B:R} (hst:s⊆t) (E:∀ q∈s,0<=f q) (F:∀ q∈s,f q<=B) {K:ℕ} (G:t.card<=K) (D:1<=B):∏ q∈s,f q<=B^K:=
 ((yo E F).trans_eq (prod_const _)).trans ((pow_le_pow_right₀ D (C hst)).trans (pow_le_pow_right₀ D G))
lemma bP (N:ℕ):∏ q∈(Icc 11 N).filter Nat.Prime,(1+W q/(q:R))<=(250/100:R):=by
 let P:=(Icc 11 N).filter Nat.Prime;let v:=P.filter (·<=97);let y:=P.filter (101<=·);let f:=λ q:ℕ=>1+W q/(q:R);have e:P=v∪y:=by ext q;simp only[mU,l,P,v,y,ag];exact ⟨λ ⟨A,c⟩=>(bk c A.1).imp (λ B=>⟨⟨A,c⟩,B⟩) (λ w=>⟨⟨A,c⟩,w⟩),by rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h⟩
 have b:Disjoint v y:=by rw[X];intro q h1 h2;have:=(l.mp h1).2;have:=(l.mp h2).2;omega
 change ∏ q∈P,f q<=(250/100:R);rw[e,prod_union b];have j:∏ q∈v,f q<=(225/100:R):=by{have D:v⊆P1:=λ q u=>let ⟨hP,B⟩:=l.mp u;let ⟨A,c⟩:=l.mp hP;aP c (ag.mp A).1 B;exact (prod_le_prod_of_subset_of_one_le D (λ q u=>by have o:2<=q:=by{have:=D u;simp only[mI,mem_singleton] at this;omega};linarith [a9 o,af (a9 o) (cN q)]) (λ q u _=>by have o:2<=q:=by{simp only[mI,mem_singleton] at u;omega};linarith [af (a9 o) (cN q)])).trans bO};have g:∏ q∈y,f q<=(111/100:R):=by{have hb:exp (20*(1/198:R))<=111/100:=by{have E:exp (5/99:R)<=99/94:=(by rw[exp_neg,inv_inv]:exp (5/99:R)=(exp (-(5/99:R)))⁻¹) ▸ (yO (by norm_num) (by linarith [yD (-(5/99:R))]:(94/99:R)<=exp (-(5/99:R)))).trans (by norm_num);rw[show (20:R)*(1/198:R)=5/99+5/99 by norm_num,exp_add];nlinarith [zK (5/99:R)]};exact (w2 N (λ q=>(q:R)) cN (λ q hq=>by positivity)).trans ((exp_le_exp.mpr (by linarith [show ∑ k∈Icc 50 N,(1:R)/((2*k+1:ℕ)*(2*k+1:ℕ):R)<=1/198 by simpa only[← sq] using bm N])).trans hb)};exact (mM j g (aB (λ q u=>by have w:=(l.mp u).2;linarith [a9 (by omega:2<=q),af (a9 (by omega:2<=q)) (cN q)])) (by norm_num)).trans (by norm_num)
lemma bQ (N:ℕ):∏ q∈(Icc 11 N).filter Nat.Prime,(1+W q/sqrt (q:R))<=(10^5:R):=by
 let P:=(Icc 11 N).filter Nat.Prime;let u:=P.filter (·<=19);let v:=P.filter (λ q=>23<=q/\q<=97);let y:=P.filter (101<=·);let D:FN:={11,13,17,19};let E:FN:={23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};let f:=λ q:ℕ=>1+W q/sqrt (q:R);have A:P=u∪(v∪y):=by{ext q;simp only[mU,l,P,u,v,y,ag];refine ⟨λ ⟨c,j⟩=>?_,by rintro (⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩) <;> exact h⟩;rcases le_or_gt q 19 with B | _ <;>[exact Or.inl ⟨⟨c,j⟩,B⟩;{rcases bk j c.1 with T | s <;>[{have o:23<=q:=by{by_contra I;have:q<=22:=by{omega};interval_cases q <;> norm_num at j};exact Or.inr (Or.inl ⟨⟨c,j⟩,o,T⟩)};exact Or.inr (Or.inr ⟨⟨c,j⟩,s⟩)]}]};have z8:Disjoint u (v∪y):=by{rw[X];intro q h1 h2;have:=(l.mp h1).2;rcases mU.mp h2 with zg | zf <;>[{have:=(l.mp zg).2.1;omega};{have:=(l.mp zf).2;omega}]};have Y:Disjoint v y:=by{rw[X];intro q h1 h2;have:=(l.mp h1).2.2;have:=(l.mp h2).2;omega};change ∏ q∈P,f q<=(10^5:R);rw[A,prod_union z8,prod_union Y];have w:∀ q,11<=q->0<=f q:=λ q t=>by{linarith [a9 (by omega:2<=q),af (a9 (by omega:2<=q)) (sqrt_nonneg q)]};have S:∏ q∈u,f q<=30:=(w6 (λ q t=>by{rcases l.mp t with ⟨F,B⟩;rcases l.mp F with ⟨c,j⟩;have J:=(ag.mp c).1;exact (by decide:∀ x∈Icc 11 19,x%2≠0->x%3≠0->x∈D) q (ag.mpr ⟨J,B⟩) (λ h=>by{have:=(pq prime_two j).mp (dvd_of_mod_eq_zero h);omega}) (λ h=>by{have:=(pq (by norm_num:Nat.Prime 3) j).mp (dvd_of_mod_eq_zero h);omega})}:u⊆D) (λ q t=>w q (ag.mp (l.mp (l.mp t).1).1).1) (λ q t=>(by{have U:11<=q:=(ag.mp (l.mp (l.mp t).1).1).1;have G:(3:R)<=sqrt (q:R):=le_sqrt_of_sq_le (by exact_mod_cast (by omega:3^2<=q));linarith only[dR (bv U) (sqrt_nonneg q),dL (by norm_num:(0:R)<=4) (by norm_num) G]}:f q<=(7/3:R))) (by decide:D.card<=4) (by norm_num)).trans (by norm_num);have Q:∏ q∈v,f q<=250:=(w6 (λ q t=>by{rcases l.mp t with ⟨F,o,T⟩;have H:=aP (l.mp F).2 (by omega) T;simp only[E,mI,mem_singleton] at H ⊢;rcases H with rfl | rfl | rfl | rfl | K <;> [omega;omega;omega;omega;exact K]}:v⊆E) (λ q t=>w q (by have:=(l.mp t).2.1;omega)) (λ q t=>(by{have o:23<=q:=(l.mp t).2.1;have G:(4:R)<=sqrt (q:R):=le_sqrt_of_sq_le (by exact_mod_cast (by omega:4^2<=q));linarith only[dR (bC o) (sqrt_nonneg q),dL (by norm_num:(0:R)<=3/2) (by norm_num) G]}:f q<=(11/8:R))) (by decide:E.card<=17) (by norm_num)).trans (by norm_num);have Z:∏ q∈y,f q<=10:=by{have L:exp (20*(1/9:R))<=10:=by{have zd:exp 2<=(2.72:R)^2:=by{have I:=exp_one_lt_d9;rw[show (2:R)=((2:ℕ):R)*1 by norm_num,exp_nat_mul];exact pL (zK 1).le (by linarith only[I]) 2};have zc:exp (1/4:R)<=4/3:=(by rw[exp_neg,inv_inv]:exp (1/4:R)=(exp (-(1/4:R)))⁻¹) ▸ (yO (by norm_num) (by linarith [yD (-(1/4:R))]:(3/4:R)<=exp (-(1/4:R)))).trans (by norm_num);linarith only[exp_le_exp.mpr (by norm_num:(20:R)*(1/9)<=2+1/4),show exp (2+1/4:R)=exp 2*exp (1/4:R) from exp_add _ _,mM zd zc (zK _).le (by positivity)]};exact (w2 N (λ q=>sqrt (q:R)) (λ q=>sqrt_nonneg q) (λ q hq=>zZ.mpr (by positivity))).trans ((exp_le_exp.mpr (by linarith [aK N])).trans L)};have e:0<=∏ q∈y,f q:=aB (λ q t=>w q (by have:=(l.mp t).2;omega));exact (mM S (mM Q Z e (by norm_num)) (zR (aB (λ q t=>w q (by have:=(l.mp t).2.1;omega))) e) (by norm_num)).trans (by norm_num)
lemma bM (x:ℕ):0<=ah x:=by
 dsimp[ah];refine aB (λ q hq=>?_);have y:q.Prime:=pM (l.mp hq).1;have w:2<=q:=y.two_le;linarith [a9 w,show (1-1/(q:R))⁻¹^16=1+W q by dsimp[W];ring]
lemma bw (S:FN):sqrt ((∏ q∈S,q:ℕ):R)=∏ q∈S,sqrt (q:R):=by
 induction S using induction_on with
 | empty=>simp
 | insert a S ha ih =>{rw[prod_insert ha,prod_insert ha,Nat.cast_mul,Real.sqrt_mul (cN a),ih]}
lemma bn {N:ℕ} (P:10^25<=N) (D:Bool) (M:zA):∑ x∈J N D M,ah x<=(251/100:R)*((Y M:R)/210*(N:R)):=by
 let v:=(Icc 11 N).filter Nat.Prime;let r:=J N D M;let y:R:=(Y M:R)/210*(N:R);have j:∀ x∈r,ah x=∑ S∈v.powerset,if (∏ q∈S,q) ∣ x then ∏ q∈S,W q else 0:=λ x I=>by{have w:=ag.mp (aC.mp I).1;let c:=pF x;have G:c⊆v:=λ q o=>let ⟨A,ze⟩:=l.mp o;l.mpr ⟨ag.mpr ⟨ze,(le_of_dvd (by omega) (dvd_of_mem_primeFactors A)).trans w.2⟩,pM A⟩;have h1:ah x=∑ S∈c.powerset,∏ q∈S,W q:=by{dsimp[ah];rw[show ∏ q∈c,(1-1/(q:R))⁻¹^16=∏ q∈c,(1+W q) from prod_congr rfl (λ q _=>by{dsimp[W];ring}),yi]};have u:∀ S∈v.powerset,(S∈c.powerset<->(∏ q∈S,q) ∣ x):=λ S E=>by{have h:∀ q∈S,q.Prime:=λ q o=>(l.mp (aq.mp E o)).2;rw[aq,ar h];exact ⟨λ Z q o=>dvd_of_mem_primeFactors (l.mp (Z o)).1,λ H q o=>l.mpr ⟨mem_primeFactors.mpr ⟨h q o,H q o,by omega⟩,(ag.mp (l.mp (aq.mp E o)).1).1⟩⟩};have i:∑ S∈c.powerset,∏ q∈S,W q=∑ S∈v.powerset.filter (λ S=>(∏ q∈S,q) ∣ x),∏ q∈S,W q:=a0 (by ext S;simp only[l];exact ⟨λ Z=>let s:=aq.mpr ((aq.mp Z).trans G);⟨s,(u S s).mp Z⟩,λ ⟨s,H⟩=>(u S s).mpr H⟩) (λ _ _=>rfl);rw[h1,i,sum_filter]};have z4:∑ x∈r,ah x=∑ S∈v.powerset,(∏ q∈S,W q)*((r.filter (λ x=>(∏ q∈S,q) ∣ x)).card:R):=by{rw[a0 rfl j,yE];exact a0 rfl (λ S _=>by{rw[yI,cast_sum,zF];exact a0 rfl (λ x _=>by split_ifs <;> ring)})};have g:∀ S∈v.powerset,(∏ q∈S,W q)*((r.filter (λ x=>(∏ q∈S,q) ∣ x)).card:R)<=y*(∏ q∈S,(W q/(q:R)))+48*sqrt (N:R)*(∏ q∈S,(W q/sqrt (q:R))):=λ S E=>by
  have s:=aq.mp E;have h:∀ q∈S,q.Prime:=λ q o=>(l.mp (s o)).2;have F:∀ q∈S,11<=q:=λ q o=>(ag.mp (l.mp (s o)).1).1;have z5:0<=∏ q∈S,W q:=aB (λ q o=>a9 (by have:=F q o;omega));let d:=∏ q∈S,q;have Q:0<d:=prod_pos λ q o=>by have:=F q o;omega
  have e:((r.filter (λ x=>d ∣ x)).card:R)<=y/(d:R)+48*sqrt (N:R)/sqrt (d:R):=by{by_cases zj:d<=N <;>[{have L:=(yB.mp (ai N d Q (xZ h F) D M)).2;have zl:(Y M:R)<=48:=by{exact_mod_cast ax M};have b:=zZ.mpr (by positivity:(0:R)<d);have U:(48:R)<=48*sqrt (N:R)/sqrt (d:R):=by{rw[lD b];linarith [z (sqrt_le_sqrt (nR zj)) (by norm_num:(0:R)<=48)]};dsimp[y,r] at L ⊢;linarith only[L,zl,U]};{have zc:r.filter (λ x=>d ∣ x)=∅:=by{ext x;simp only[l,yN,iff_false,not_and];intro I B;have w:=ag.mp (aC.mp I).1;have:=le_of_dvd w.1 B;omega};rw[zc,card_empty,cast_zero];positivity}]};linarith only[z e z5,(by{rw[yZ,← show (d:R)=∏ q∈S,(q:R) by{dsimp[d];rw[xL]}];ring}:(∏ q∈S,W q)*(y/(d:R))=y*∏ q∈S,(W q/(q:R))),(by{rw[yZ,← bw S];ring}:(∏ q∈S,W q)*(48*sqrt (N:R)/sqrt (d:R))=48*sqrt (N:R)*∏ q∈S,(W q/sqrt (q:R)))]
 have p:∑ x∈r,ah x<=y*(250/100:R)+48*sqrt (N:R)*(10^5:R):=by{rw[z4];exact (sL g).trans ((by{rw[xK,← zF,← zF,yi,yi]}:∑ S∈v.powerset,(y*(∏ q∈S,(W q/(q:R)))+48*sqrt (N:R)*(∏ q∈S,(W q/sqrt (q:R))))=y*(∏ q∈v,(1+W q/(q:R)))+48*sqrt (N:R)*(∏ q∈v,(1+W q/sqrt (q:R)))).trans_le (by linarith only[z (bP N) (by positivity:0<=y),z (bQ N) (by positivity:0<=48*sqrt (N:R))]))};have K:48*sqrt (N:R)*(10^5:R)<=(1/100:R)*y:=by{have zd:(1:R)<=(Y M:R):=by{exact_mod_cast aL M};have z8:=yG P;have k:(48*(10^5:R)*21000*sqrt (N:R))^2<=(N:R)^2:=by{rw[mul_pow,sq_sqrt (cN N)];nlinarith only[z8]};linarith only[le_of_sq_le_sq k (cN N),(by{dsimp[y];nlinarith only[zd,cN N]}:(1/210:R)*(N:R)<=y)]};dsimp[y] at p K;linarith only[p,K]
lemma be {N:ℕ} (Q:10^25<=N) (D:Bool) (M:zA) {w:FN} (k:w⊆J N D M) (h:w.card<=zB N) (j:M≠f3->w=∅):∑ x∈J N D M \ w,ah x<=(252/100:R)*(((J N D M \ w).card:R)):=by
 let t:=J N D M;let s:=t \ w;have u:(Y M:R)/210*(N:R)-48<=(t.card:R):=by{have:=(yB.mp (xF N D M)).1;dsimp[t];linarith only[this]};have v:(s.card:R)+(w.card:R)=(t.card:R):=by{exact_mod_cast (by{rw[cS k];exact sub_add_cancel (C k)}:(t \ w).card+w.card=t.card)};have r:(Y M:R)/210*(N:R)<=(1003/1000:R)*(s.card:R):=by{have g:=yG Q;by_cases P:M=f3 <;>[{subst P;have b:(Y f3:R)=48:=by{norm_num [Y]};have f:=(zV Q).2.trans (dL (cN N) (by norm_num) (by nlinarith only[zN Q]):(N:R)/(40*log N)<=(N:R)/(40*57));have B:=(nR h).trans f;rw[b] at u ⊢;linarith only[u,v,B,g]};{have K:(w.card:R)=0:=by{simp[j P]};have G:(1:R)<=(Y M:R):=by{exact_mod_cast aL M};linarith only[u,v,K,(by nlinarith only[G,cN N]:(1/210:R)*(N:R)<=(Y M:R)/210*(N:R)),g]}]};have e:∑ x∈s,ah x<=∑ x∈t,ah x:=zY sD (λ x _ _=>bM x);linarith only[e,bn Q D M,z r (by norm_num:(0:R)<=251/100),cN s.card]
def H {m n:ℕ} {F:FN} {D:zA} (y:L m n F D ≃ E (m*n) F D) (v:Pm m n):ℕ:=if hv:v∈L m n F D then (y ⟨v,hv⟩).1 else 1
def ac {m n:ℕ} {F:FN} {D:zA} (w:L m n F D ≃ E (m*n) F D) (t:FN):Finset (Pm m n):=(zC (L m n F D)).filter (λ u =>
 ∃ y∈t,∀ v∈gN m n u,Co y (H w v))
def aQ (x:ℕ):R:=∏ q∈pF (x),(1-1/(q:R))⁻¹^4
lemma cc (x:ℕ):0<=aQ x:=by
 dsimp[aQ];refine aB (λ q hq=>?_);have w:q.Prime:=pM (l.mp hq).1;have v:(2:R)<=q :=(by exact_mod_cast w.two_le);have y:(0:R) < q :=(by linarith);have D:0<=1-1/(q:R) :=(by rw[yA,div_le_one y];linarith);exact zi (inv_nonneg.mpr D) 4
lemma c7 (x:ℕ):aQ x^4=ah x:=by
 dsimp[aQ,ah];rw[← prod_pow];refine prod_congr rfl (λ q _=>?_);rw[← pow_mul]
lemma cd (x:ℕ):1<=ah x:=by
 dsimp[ah];have v:∏ _q∈pF (x),(1:R) <=
  ∏ q∈pF (x),(1-1/(q:R))⁻¹^16:=by
  refine yo (λ _ _=>zero_le_one) (λ q hq=>?_);have w:q.Prime:=pM (l.mp hq).1;have u:(2:R)<=q :=(by exact_mod_cast w.two_le);have y:(0:R) < q :=(by linarith);have v:1-1/(q:R)<=1 :=(by linarith [af (by norm_num:(0:R)<=1) y.le]);have D:0 < 1-1/(q:R) :=(by rw[sub_pos,div_lt_one y];linarith);exact one_le_pow₀ ((one_le_inv₀ D).mpr v)
 simpa using v
lemma bf (a b c d:R):a*b*c*d<=(a^4+b^4+c^4+d^4)/4:=by
 have h1:0<=(a^2-b^2)^2+(c^2-d^2)^2+2*(a*b-c*d)^2 :=(by positivity);have h2:a^4+b^4+c^4+d^4-4*(a*b*c*d)=(a^2-b^2)^2+(c^2-d^2)^2+2*(a*b-c*d)^2 :=(by ring);linarith only[h1,h2]
lemma bJ {α:Type*} [zP α] (s:Finset α) (f:α->R) (H:s.card<=4):∏ x∈s,f x<=(∑ x∈s,(f x^4-1))/4+1:=by
 by_cases h0:s=∅ <;>[{subst h0;simp};skip];obtain ⟨r,B⟩:=z_.mpr h0;let v:=s.erase r;have c:s=insert r v:=(yR B).symm;have u:r∉v:=xA r s;by_cases Z:v=∅ <;>[{rw[c,prod_insert u,sum_insert u,Z,prod_empty,mul_one,sum_empty,add_zero];linarith only[bf (f r) 1 1 1]};skip];obtain ⟨t,e⟩:=z_.mpr Z;let w:=v.erase t;have A:v=insert t w:=(yR e).symm;have o:t∉w:=xA t v;by_cases T:w=∅ <;>[{rw[c,prod_insert u,sum_insert u,A,prod_insert o,sum_insert o,T,prod_empty,mul_one,sum_empty,add_zero];linarith only[bf (f r) (f t) 1 1]};skip];obtain ⟨p,g⟩:=z_.mpr T;let y:=w.erase p;have D:w=insert p y:=(yR g).symm;have b:p∉y:=xA p w;by_cases S:y=∅ <;>[{rw[c,prod_insert u,sum_insert u,A,prod_insert o,sum_insert o,D,prod_insert b,sum_insert b,S,prod_empty,mul_one,sum_empty,add_zero];linarith only[bf (f r) (f t) (f p) 1]};skip];obtain ⟨k,i⟩:=z_.mpr S;let j:=y.erase k;have G:y=insert k j:=(yR i).symm;have F:k∉j:=xA k y;have E:j=∅:=card_eq_zero.mp (by have:=yH B;have:=yH e;have:=yH g;have:=yH i;have:=yP.mpr ⟨t,e⟩;have:=yP.mpr ⟨p,g⟩;have:=yP.mpr ⟨k,i⟩;dsimp[j,y,w,v] at *;omega);rw[c,prod_insert u,sum_insert u,A,prod_insert o,sum_insert o,D,prod_insert b,sum_insert b,G,prod_insert F,sum_insert F,E,prod_empty,mul_one,sum_empty,add_zero];linarith only[bf (f r) (f t) (f p) (f k)]
lemma ad {m n:ℕ} (G:10^25<=m*n) {F:FN} (w:F⊆zE (m*n)) (y:F.card=zB (m*n)) (D:zA):(L m n F D).card=(E (m*n) F D).card:=by
 dsimp[L];have v:an m n F D<=al m n F D :=(by dsimp[al];exact Nat.le_add_right _ _);rw[yY v (aA G w y D)];have:=@ak m n F D;omega
lemma aa {m n:ℕ} (hm:3<=m) (W:m<=n) (H:10^25<=m*n) {G:FN} (j:G⊆zE (m*n)) (r:G.card=zB (m*n)) (D:zA):(zC (L m n G D)).card<=(E (m*n) G D).card+m/\(E (m*n) G D).card<=(zC (L m n G D)).card+4*m/\(1/220:R)*((m*n:ℕ):R)<=((zC (L m n G D)).card:R)/\((E (m*n) G D).card:R)<=(1001/1000:R)*((zC (L m n G D)).card:R):=by
 have I:=Nat.le_add_right (an m n G D) (E (m*n) G D).card;have K:=aA H j r D;have zb:=@ak m n G D;have Q:(zC (L m n G D)).card<=(E (m*n) G D).card+m:=by{have h1:=wG (m:=m) (n:=n) (by omega) I K;change (zC (L m n G D)).card<=al m n G D-an m n G D+m at h1;omega};have g:(E (m*n) G D).card<=(zC (L m n G D)).card+4*m:=by{have h1:=xs (m:=m) (n:=n) (by omega) (by omega) I K;change al m n G D-an m n G D<=(zC (L m n G D)).card+4*m at h1;omega};let N:=m*n;have w:=yG H;have S:(1/215:R)*(N:R)<=((E N G D).card:R):=by{let u:=J N false D;have F:=(yB.mp (xF N false D)).1;have P:(1:R)<=(Y D:R):=by{exact_mod_cast aL D};have v:(Y D:R)/210*(N:R)-48<=(u.card:R):=by{linarith only[F]};by_cases B:D=f3;{have k:G⊆u:=λ e he=>l.mpr ⟨(l.mp (j he)).1,B ▸ xD H (j he)⟩;have A:((u \ G).card:R)+(G.card:R)=(u.card:R):=by{exact_mod_cast (by{rw[cS k];exact sub_add_cancel (C k)}:(u \ G).card+G.card=u.card)};have b:(zB N:R)<=(N:R)/2280:=(zV H).2.trans (dL (cN N) (by norm_num) (by nlinarith only[zN H]));have Z:(G.card:R)=(zB N:R):=by{exact_mod_cast r};have U:(Y D:R)=48:=by{rw[B];norm_num [Y]};have t:E N G D=u \ G:=by{dsimp[E];rw[if_pos B]};rw[t];rw[U] at v;linarith only[v,A,Z,b,w]};{have t:E N G D=u:=by{dsimp[E];rw[if_neg B]};rw[t];have p:(1/210:R)*(N:R)<=(Y D:R)/210*(N:R):=by{nlinarith only[P,w]};linarith only[v,p,w]}};have s:((E N G D).card:R)<=((zC (L m n G D)).card:R)+4*(m:R):=by{exact_mod_cast g};have i:4*(m:R)<=(N:R)/10^11:=by{linarith only[xT W H]};have h:(1/220:R)*(N:R)<=((zC (L m n G D)).card:R):=by{linarith only[S,s,i,w]};exact ⟨Q,g,h,(by linarith only[s,i,h,w])⟩
lemma bg {α u:Type*} [zP α] [zP u] (s:Finset α) (t:α->Finset u) (f:u->ℕ) (r:∀ a∈s,∀ b∈t a,1<=f b):∏ b∈s.biUnion t,f b<=∏ a∈s,∏ b∈t a,f b:=by
 induction s using induction_on with
 | empty=>simp
 | insert a s ha ih =>
  have v:∀ b∈t a,1<=f b:=λ b hb=>r a (mem_insert_self _ _) b hb;have w:∀ a'∈s,∀ b∈t a',1<=f b:=λ a' ha'=>r a' (mem_insert_of_mem ha');rw[biUnion_insert,prod_insert ha];have y:t a∪s.biUnion t=(t a \ s.biUnion t)∪s.biUnion t:=(sdiff_union_self_eq_union).symm;rw[y,prod_union sdiff_disjoint];have h1:∏ b∈t a \ s.biUnion t,f b<=∏ b∈t a,f b:=prod_le_prod_of_subset_of_one_le sD (λ _ _=>zero_le _)
   (λ b hb _=>v b hb)
  exact Nat.mul_le_mul h1 (ih w)
lemma aU {α k:Type*} [zP α] [zP k] (s:Finset α) (t:α->Finset k) (g:k->R) (p:∀ a∈s,∀ b∈t a,0<=g b) (r:∀ a∈s,∀ b∈t a,g b<=1):∏ a∈s,∏ b∈t a,g b<=∏ b∈s.biUnion t,g b:=by
 induction s using induction_on with
 | empty=>simp
 | insert a s ha ih =>
  have o:∀ b∈t a,0<=g b:=λ b hb=>p a (mem_insert_self _ _) b hb;have i:∀ b∈t a,g b<=1:=λ b hb=>r a (mem_insert_self _ _) b hb;have w:∀ a'∈s,∀ b∈t a',0<=g b:=λ a' ha'=>p a' (mem_insert_of_mem ha');have j:∀ a'∈s,∀ b∈t a',g b<=1:=λ a' ha'=>r a' (mem_insert_of_mem ha');rw[biUnion_insert,prod_insert ha];have y:t a∪s.biUnion t=(t a \ s.biUnion t)∪s.biUnion t:=(sdiff_union_self_eq_union).symm;rw[y,prod_union sdiff_disjoint];have h1:∏ b∈t a,g b<=∏ b∈t a \ s.biUnion t,g b:=Finset.prod_le_prod_of_subset_of_le_one sD (λ b hb=>o b hb)
   (λ b hb _=>i b hb)
  have u:0<=∏ b∈s,∏ b'∈t b,g b':=aB (λ a' ha'=>aB (λ b hb=>w a' ha' b hb));have v:0<=∏ b∈t a \ s.biUnion t,g b:=aB (λ b hb=>o b (a7.mp hb).1);exact mM h1 (ih w j) u v
lemma w7 {N:ℕ} {w:FN} {A:zA} {y:ℕ} (D:y∈I N w A):y∈oL N/\zH y=A:=by
 dsimp[I] at D;split_ifs at D <;> [exact (l.mp (a7.mp D).1);exact (l.mp D)]
lemma xR {N:ℕ} {F:FN} {D:zA} {e:ℕ} (he:e∈E N F D):e∈eL N/\zH e=D:=by
 dsimp[E] at he;split_ifs at he <;> [exact (l.mp (a7.mp he).1);exact (l.mp he)]
lemma xS {N:ℕ} (G:10^25<=N) (D:Bool) {s:FN} (F:s⊆if D then zJ N else zE N) (hc:s.card=zB N) (M:zA):∃ u:FN,(if D then I N s M else E N s M)=J N D M \ u/\u⊆J N D M/\u.card<=zB N/\(M≠f3->u=∅):=by
 by_cases hm:M=f3
 . refine ⟨s,?_,?_,hc.le,λ h=>absurd hm h⟩
   {cases D <;> simp[I,E,hm,f3]};{intro e he;cases D <;> simp at F <;> [exact l.mpr ⟨(l.mp (F he)).1,hm ▸ xD G (F he)⟩;exact l.mpr ⟨(l.mp (F he)).1,hm ▸ xE G (F he)⟩]}
 {refine ⟨∅,?_,empty_subset _,by simp,λ _=>rfl⟩;cases D <;> simp[I,E,hm,f3]}
private noncomputable def bL_box : PLift (
  ∀ {m n:ℕ} (_hm:3<=m) (_xg:m<=n) (_W:10^25<=m*n) {j J:FN} (_z7:j⊆zJ (m*n)) (_za:j.card=zB (m*n)) (_K:J⊆zE (m*n)) (_T:J.card=zB (m*n)) {D A:zA} (_yw:a8 A D=true) (w:L m n J D ≃ E (m*n) J D) {p:FN} (_zk:p⊆I (m*n) j A) (_y4:(1/2:R)*((I (m*n) j A).card:R)<=(p.card:R)),
  (p.card:R)/((I (m*n) j A).card:R)<=((ac w p).card:R)/((zC (L m n J D)).card:R)) :=
  ⟨fun {m n} hm xg W {j J} z7 za K T {D A} yw w {p} zk y4 => by
 let N:=m*n;let i:=L m n J D;let r:=zC i;let g:=E N J D;let t:=I N j A;have y2:=aa hm xg W K T D;have B:(0:R)<(r.card:R):=by{have:=y2.2.2.1;have:=nP (zD (by positivity) W);linarith};have zm:=nP (au z7 za W A);have z9:i.card=g.card:=ad W K T D;obtain ⟨yb,y7,y5,zw,zf⟩:=xS W true z7 za A;let o:=r \ ac w p;let a:R:=(975/1000:R)*(t.card:R)/((t.card:R)-(p.card:R));have zj:∀ u∈o,0<(t.card:R)-(p.card:R)/\a^4<=∏ v∈gN m n u,aQ (H w v):=λ u hu=>by{rcases a7.mp hu with ⟨zp,ye⟩;have G:gN m n u⊆i:=(l.mp zp).2;let Y:=λ v=>pF ((H w v));let z3:=(gN m n u).biUnion Y;let Pu:=∏ v∈gN m n u,∏ q∈Y v,(1-1/(q:R));have yl:∀ q∈z3,q.Prime:=λ q hq=>by{rcases ab.mp hq with ⟨_,_,yu⟩;exact pM (l.mp yu).1};have zl:∀ q∈z3,11<=q:=λ q hq=>by{rcases ab.mp hq with ⟨_,_,yu⟩;exact (l.mp yu).2};have zy:∏ q∈z3,q<=N^4:=((bg (gN m n u) Y id (λ _ _ _ hq=>by{have:=(l.mp hq).2;dsimp;omega})).trans (prod_le_prod' λ v U=>by{have f:=G U;have P:=mE.mp (xR (w ⟨v,f⟩).2).1;have c:H w v=(w ⟨v,f⟩).1:=by{dsimp[H];rw[dif_pos f]};rw[show Y v=pF ((w ⟨v,f⟩).1) by dsimp[Y];rw[c]];exact (le_of_dvd P.1 ((prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _))).trans P.2.1})).trans (by rw[prod_const];exact Nat.pow_le_pow_right (zD (by norm_num:0<10^25) W) (c4 u));have zd:=aI W yl zl zy true A y5 zw zf;rw[if_pos rfl] at y7;rw[← y7] at zd;let yx:=t.filter (λ y=>∀ q∈z3,¬ q ∣ y);have y8:Disjoint yx p:=by{rw[X];intro y yz xb;apply ye;refine l.mpr ⟨zp,y,xb,λ v U=>?_⟩;have f:=G U;have c:H w v=(w ⟨v,f⟩).1:=by{dsimp[H];rw[dif_pos f]};obtain ⟨z5,y0⟩:=w7 (l.mp yz).1;obtain ⟨M,y1⟩:=xR (w ⟨v,f⟩).2;rw[c];exact (aW z5 M (by rw[y0,y1];exact yw)).mpr (λ q hq=>(l.mp yz).2 q (ab.mpr ⟨v,U,by dsimp[Y];rwa[c]⟩))};have F:(yx.card:R)+(p.card:R)<=(t.card:R):=by{exact_mod_cast (by{rw[← yU y8];exact C (union_subset (filter_subset _ _) zk)}:yx.card+p.card<=t.card)};have zh:0<∏ q∈z3,(1-1/(q:R)):=prod_pos λ q hq=>by{have:=zl q hq;have b:=nP (by omega:0<q);rw[sub_pos,div_lt_one b];exact_mod_cast (by omega:1<q)};have S:0<(t.card:R)-(p.card:R):=by{have:=zS (zS (by norm_num:(0:R)<975/1000) zh) zm;linarith only[this,zd,F]};refine ⟨S,?_⟩;have zb:Pu<=∏ q∈z3,(1-1/(q:R)):=aU (gN m n u) Y (λ q=>1-1/(q:R)) (λ _ _ q hq=>by{have:=(l.mp hq).2;have b:=nP (by omega:0<q);rw[yA,div_le_one b];exact_mod_cast (by omega:1<=q)}) (λ _ _ q _=>by linarith [af (by norm_num:(0:R)<=1) (cN q)]);have yk:∏ v∈gN m n u,aQ (H w v)=Pu⁻¹^4:=by{dsimp[aQ,Pu,Y];simp_rw[prod_pow,prod_inv_distrib]};have z6:0<Pu:=prod_pos λ _ _=>prod_pos λ q hq=>by{have:=(l.mp hq).2;have b:=nP (by omega:0<q);rw[sub_pos,div_lt_one b];exact_mod_cast (by omega:1<q)};have zu:a<=Pu⁻¹:=((by{dsimp[a];rw[← one_div,yK S zh,one_mul];linarith only[zd,F]}:a<=(∏ q∈z3,(1-1/(q:R)))⁻¹)).trans (yO z6 zb);rw[yk];exact pL (by positivity) zu 4};by_cases x7:o=∅
 . exact ((div_le_one zm).mpr (nR (C zk))).trans ((one_le_div B).mpr (nR (C λ u hu=>by{by_contra xe;have:u∈o:=a7.mpr ⟨hu,xe⟩;rw[x7] at this;exact (yN u) this})))
 {obtain ⟨yy,yr⟩:=z_.mpr x7;have S:=(zj yy yr).1;have zr:(o.card:R)*a^4<=∑ u∈r,∏ v∈gN m n u,aQ (H w v):=(by{rw[am,nsmul_eq_mul]}:(o.card:R)*a^4=∑ _u∈o,a^4).trans_le ((sL λ u hu=>(zj u hu).2).trans (zY sD λ _ _ _=>aB λ _ _=>cc _));have zq:∑ u∈r,∏ v∈gN m n u,aQ (H w v)<=(253/100:R)*(r.card:R):=by{have h1:∑ u∈r,∏ v∈gN m n u,aQ (H w v)<=∑ u∈r,((∑ v∈gN m n u,(ah (H w v)-1))/4+1):=sL λ u _=>(bJ (gN m n u) (λ v=>aQ (H w v)) (c4 u)).trans_eq (by congr 2;exact a0 rfl λ v _=>by rw[c7]);have h2:∑ u∈r,((∑ v∈gN m n u,(ah (H w v)-1))/4+1)=(∑ u∈r,∑ v∈gN m n u,(ah (H w v)-1))/4+(r.card:R):=by{rw[xK,am,nsmul_eq_mul,mul_one,← Finset.sum_div]};have ys:∑ u∈r,∑ v∈gN m n u,(ah (H w v)-1)<=4*∑ v∈i,(ah (H w v)-1):=by{have yt:∑ u∈r,∑ v∈gN m n u,(ah (H w v)-1)=∑ u∈r,∑ v∈i,(if v∈gN m n u then ah (H w v)-1 else 0):=a0 rfl λ u hu=>by{rw[← sum_filter,Finset.filter_mem_eq_inter,inter_eq_right.mpr (l.mp hu).2]};rw[yt,yE,zF];refine sL λ v _=>?_;rw[← sum_filter,am,nsmul_eq_mul];exact V (nR ((C (λ u hu=>by{rcases l.mp hu with ⟨x1,xc⟩;have zp:=(l.mp x1).1;exact l.mpr ⟨zp,(mem_gridNeighbors zp).mp xc⟩}:r.filter (λ u=>v∈gN m n u)⊆(Us m n).filter (λ u=>gridAdj m n u v))).trans (card_whiteNeighbors_le_four v))) (by linarith only[cd (H w v)])};have yg:∑ v∈i,(ah (H w v)-1)<=(152/100:R)*(i.card:R):=by{have xa:∑ v∈i,ah (H w v)=∑ e∈g,ah e:=sum_bij (λ v U=>(w ⟨v,U⟩).1) (λ v U=>(w ⟨v,U⟩).2) (λ _ _ _ _ he=>congrArg Subtype.val (w.injective (zO he))) (λ e he=>⟨(w.symm ⟨e,he⟩).1,(w.symm ⟨e,he⟩).2,congrArg Subtype.val (w.apply_symm_apply ⟨e,he⟩)⟩) (λ v U=>by{dsimp[H];rw[dif_pos U]});obtain ⟨yc,y9,y6,zx,zg⟩:=xS W false K T D;have z8:=be W false D y6 zx zg;rw[if_neg Bool.false_ne_true] at y9;rw[← y9] at z8;rw[zU,am,nsmul_eq_mul,mul_one,xa,z9];linarith only[z8]};have y3:(i.card:R)<=(1001/1000:R)*(r.card:R):=z9 ▸ y2.2.2.2;linarith only[h1,h2,ys,yg,y3]};let δ:R:=(p.card:R)/(t.card:R);have zn:((t.card:R)-(p.card:R))/(t.card:R)=1-δ:=by{dsimp[δ,t,N] at *;have:=zm.ne';field_simp};have Z:0<1-δ:=by{rw[← zn];positivity};have yd:1/2<=δ:=by{dsimp[δ];rw[lD zm];linarith only[y4]};have ya:1-δ<=1/2:=by{linarith only[yd]};have zc:=zr.trans zq;have Q:(o.card:R)/(r.card:R)<=(253/100:R)*((1-δ)/(975/1000:R))^4:=by{have ze:a=(975/1000:R)/(1-δ):=by{dsimp[a];rw[← zn];field_simp};rw[ze,div_pow] at zc;have zt:0<(975/1000:R)^4:=by{positivity};have zz:=yC Z 4;have yh:(o.card:R)*(975/1000:R)^4<=(253/100:R)*(r.card:R)*(1-δ)^4:=by{have yf:(o.card:R)*((975/1000:R)^4/(1-δ)^4)=((o.card:R)*(975/1000:R)^4)/(1-δ)^4:=by{ring};rw[yf,dV zz] at zc;exact zc};rw[dV B];exact le_of_mul_le_mul_right (by linarith only[yh,show (253/100:R)*((1-δ)/(975/1000:R))^4*(r.card:R)*(975/1000:R)^4=(253/100:R)*(r.card:R)*(1-δ)^4 by field_simp]) zt};have yj:(253/100:R)*((1-δ)^3)/(975/1000:R)^4<=1:=by{have h1:(253/100:R)*((1-δ)^3)/(975/1000:R)^4<=(253/100:R)*((1/2:R)^3)/(975/1000:R)^4:=by{gcongr};linarith only[h1,show (253/100:R)*((1/2:R)^3)/(975/1000:R)^4<=1 by norm_num]};rw[show (253/100:R)*((1-δ)/(975/1000:R))^4=((253/100:R)*((1-δ)^3)/(975/1000:R)^4)*(1-δ) by ring] at Q;have z4:(o.card:R)/(r.card:R)<=1-δ:=by{nlinarith only[Q,yj,Z]};have zv:((ac w p).card:R)+(o.card:R)=(r.card:R):=by{exact_mod_cast (by{have yv:(r \ ac w p).card+(ac w p).card=r.card:=by{have h1:=Finset.card_sdiff_add_card_inter r (ac w p);dsimp[ac] at h1 ⊢;rwa[inter_eq_right.mpr (filter_subset _ _)] at h1};dsimp[o];omega})};rw[dV B] at z4;rw[lD B];linarith only[z4,zv,B]}⟩
lemma bL {m n:ℕ} (hm:3<=m) (xg:m<=n) (W:10^25<=m*n) {j J:FN} (z7:j⊆zJ (m*n)) (za:j.card=zB (m*n)) (K:J⊆zE (m*n)) (T:J.card=zB (m*n)) {D A:zA} (yw:a8 A D=true) (w:L m n J D ≃ E (m*n) J D) {p:FN} (zk:p⊆I (m*n) j A) (y4:(1/2:R)*((I (m*n) j A).card:R)<=(p.card:R)) : (p.card:R)/((I (m*n) j A).card:R)<=((ac w p).card:R)/((zC (L m n J D)).card:R) := @bL_box.down m n hm xg W j J z7 za K T D A yw w p zk y4
def aw {α u:Type} [zP α] [zP u] (a:α) (b:u) (w:{x:α // x≠a} ≃ {y:u // y≠b}):α ≃ u where
 toFun x:=if h:x=a then b else (w ⟨x,h⟩).1
 invFun y:=if h:y=b then a else (w.symm ⟨y,h⟩).1
 left_inv x:=by
  by_cases h:x=a
  . subst h;simp
  . have v:(w ⟨x,h⟩).1≠b:=(w ⟨x,h⟩).2;dsimp;rw[dif_neg h,dif_neg v];exact congrArg Subtype.val (w.symm_apply_apply ⟨x,h⟩)
 right_inv y:=by
  by_cases h:y=b
  . subst h;simp
  . have v:(w.symm ⟨y,h⟩).1≠a:=(w.symm ⟨y,h⟩).2;dsimp;rw[dif_neg h,dif_neg v];exact congrArg Subtype.val (w.apply_symm_apply ⟨y,h⟩)
lemma aT {α:Type} [Fintype α] [zP α] (a:α):Fintype.card {x:α // x≠a}=Fintype.card α - 1:=by
 let e:{x:α // x≠a} ⊕ Unit ≃ α :=
  { toFun:=Sum.elim Subtype.val (λ _=>a)
    invFun:=λ x=>if h:x=a then Sum.inr () else Sum.inl ⟨x,h⟩
    left_inv:=λ x=>by rcases x with x | _ <;> [simp[x.2];simp]
    right_inv:=λ x=>by by_cases h:x=a <;> simp[h] }
 have hc:Fintype.card {x:α // x≠a}+1=Fintype.card α :=(by simpa[Fintype.card_sum] using Fintype.card_congr e);omega
lemma ba:∀ (n:ℕ) {t o:Type} [Fintype t] [Fintype o] [zP t] [zP o],Fintype.card t=Fintype.card o->∀ (s:Finset t) (G:Finset o),s.card=n->(UF (λ v:t ≃ o=>∀ a∈s,v a∈G)).card=dF G.card s.card*(fc (Fintype.card t-s.card)):=by
 intro n;induction n with
 | zero=>intro t o _ _ _ _ L s G D;rw[card_eq_zero.mp D,show UF (λ v:t ≃ o=>∀ a∈(∅:Finset t),v a∈G)=univ by{ext v;simp},yX,Fintype.card_equiv (Fintype.equivOfCardEq L),card_empty,wA,Nat.sub_zero,one_mul]
 | succ n ih=>
  intro t o _ _ _ _ L s G D;obtain ⟨a,ha⟩:=yP.mp (by omega:0<s.card);let J:=s.erase a;have k:J.card=n:=by{rw[yH ha,D];omega};let w:=UF (λ v:t ≃ o=>∀ x∈s,v x∈G)
  have P:w=G.biUnion (λ b=>w.filter (λ v=>v a=b)):=by{ext v;simp only[w,l,O,true_and,ab];exact ⟨λ h=>⟨v a,h a ha,h,rfl⟩,λ ⟨_,_,h,_⟩=>h⟩}
  have S:(G:Set o).PairwiseDisjoint (λ b=>w.filter (λ v=>v a=b)):=λ z9 _ Y _ c=>by{change Disjoint (w.filter (λ v=>v a=z9)) (w.filter (λ v=>v a=Y));rw[X];intro v F h2;exact c ((l.mp F).2.symm.trans (l.mp h2).2)}
  change w.card=_;rw[P,yF S]
  have M:∀ b∈G,(w.filter (λ v=>v a=b)).card=(dF (G.card-1)) n*(Fintype.card t-(n+1)).factorial:=λ b Q=>by
   let g:={x:t // x≠a};let i:={y:o // y≠b};have A:Fintype.card g=Fintype.card t-1:=aT a;have z5:Fintype.card i=Fintype.card o-1:=aT b;have W:Fintype.card g=Fintype.card i:=by{omega};let s':Finset g:=UF (λ x=>x.1∈J);let G':Finset i:=UF (λ y=>y.1∈G.erase b)
   have u:s'.card=n:=(card_bij (λ x _=>x.1) (λ x E=>(l.mp E).2) (λ _ _ _ _ he=>zO he) (λ x E=>⟨⟨x,(zo.mp E).1⟩,l.mpr ⟨O _,E⟩,rfl⟩)).trans k
   have j:G'.card=G.card-1:=(card_bij (λ y _=>y.1) (λ y H=>(l.mp H).2) (λ _ _ _ _ he=>zO he) (λ y H=>⟨⟨y,(zo.mp H).1⟩,l.mpr ⟨O _,H⟩,rfl⟩)).trans (yH Q)
   have p:(UF (λ K:g ≃ i=>∀ x∈s',K x∈G')).card=(w.filter (λ v=>v a=b)).card:=card_bij (λ K _=>aw a b K) (λ K hτ=>by{simp only[w,l,O,true_and];exact ⟨λ x E=>by by_cases r:x=a <;>[{subst r;dsimp[aw];rw[dif_pos rfl];exact Q};{have U:=(l.mp hτ).2 ⟨x,r⟩ (l.mpr ⟨O _,zo.mpr ⟨r,E⟩⟩);dsimp[aw];rw[dif_neg r];exact (zo.mp (l.mp U).2).2}],by{dsimp[aw];rw[dif_pos rfl]}⟩}) (λ τ₁ _ τ₂ _ he=>by{ext x;have F:=congrFun (congrArg DFunLike.coe he) x.1;dsimp[aw] at F;rw[dif_neg x.2,dif_neg x.2] at F;exact F}) (λ v hσ=>by{rcases l.mp hσ with ⟨e,f⟩;let K:g ≃ i:={ toFun:=λ x=>⟨v x.1,λ h=>x.2 (v.injective (h.trans f.symm))⟩, invFun:=λ y=>⟨v.symm y.1,λ h=>y.2 (by have F:=congrArg v h;rwa[v.apply_symm_apply,f] at F)⟩, left_inv:=λ x=>zO (v.symm_apply_apply x.1), right_inv:=λ y=>zO (v.apply_symm_apply y.1) };refine ⟨K,l.mpr ⟨O _,λ x E=>l.mpr ⟨O _,zo.mpr ⟨(K x).2,(l.mp e).2 x.1 (zo.mp (l.mp E).2).2⟩⟩⟩,?_⟩;ext x;dsimp[aw,K];split_ifs with r <;>[{subst r;exact f.symm};rfl]})
   rw[← p,ih W s' G' u,j,u,A];congr 2;omega
  rw[a0 rfl M,am,nsmul_eq_mul,D];by_cases z7:G=∅ <;>[{subst z7;simp};{have Z:=yP.mpr (z_.mpr z7);have T:G.card*(dF (G.card-1)) n=dF G.card (n+1):=by{have I:G.card=(G.card-1)+1:=(sub_add_cancel Z).symm;conv_rhs=>rw[I,wC,← I]};rw[Nat.cast_id,← mul_assoc,T]}]
lemma ay {α y:Type} [Fintype α] [Fintype y] [zP α] [zP y] (w:Fintype.card α=Fintype.card y) (s:Finset α) (G:Finset y):(UF (λ σ:α ≃ y=>∀ a∈s,σ a∈G)).card=dF G.card s.card*(fc (Fintype.card α - s.card)):=ba s.card w s G rfl
lemma bl {m n w y:ℕ} (i:m<=n) (hk:w+y<=n):((dF m (w+y):R)/(dF n (w+y):R))<=((dF m w:R)/(dF n w:R))*((dF m y:R)/(dF n y:R)):=by
 induction y with
 | zero=>simp
 | succ y ih=>{have o:w+y<=n:=by{omega};rw[← add_assoc,zX,zX,zX m y,zX n y];push_cast;by_cases v:m<w+y;{rw[show ((m-(w+y):ℕ):R)=0 by exact_mod_cast Nat.sub_eq_zero_of_le v.le,zero_mul,zero_div];positivity};{have t:((m-(w+y):ℕ):R)/((n-(w+y):ℕ):R)<=((m-y:ℕ):R)/((n-y:ℕ):R):=by{rw[yK (nP (by omega)) (nP (by omega)),cast_sub (by omega:w+y<=m),cast_sub o,cast_sub (by omega:y<=m),cast_sub (by omega:y<=n)];push_cast;have:=cN w;have:=nR i;nlinarith only[this,‹(m:R)<=(n:R)›]};rw[show ((m-(w+y):ℕ):R)*(dF m (w+y):R)/(((n-(w+y):ℕ):R)*(dF n (w+y):R))=(((m-(w+y):ℕ):R)/((n-(w+y):ℕ):R))*((dF m (w+y):R)/(dF n (w+y):R)) by ring,show (dF m w:R)/(dF n w:R)*(((m-y:ℕ):R)*(dF m y:R)/(((n-y:ℕ):R)*(dF n y:R)))=(((m-y:ℕ):R)/((n-y:ℕ):R))*(((dF m w:R)/(dF n w:R))*((dF m y:R)/(dF n y:R))) by ring];exact mM t (ih o) (by positivity) (by positivity)}}
lemma aV {m n k j:ℕ} (p:m<=n) (s:k<=j) (D:j<=n):((dF m j:R)/(dF n j:R))<=((dF m k:R)/(dF n k:R)):=by
 induction s with
 | refl=>exact le_rfl
 | @step j s ih =>
  have o:j<=n :=(by omega);have r:=ih o;have w:((dF m (j+1):R)/(dF n (j+1):R)) <=
   ((dF m j:R)/(dF n j:R)):=by
   rw[zX,zX];push_cast;have v:((m-j:ℕ):R)<=((n-j:ℕ):R) :=(by exact_mod_cast (Nat.sub_le_sub_right p j));have y:(0:R) < ((n-j:ℕ):R) :=(by exact_mod_cast (by omega:0 < n-j));have u:((m-j:ℕ):R)/((n-j:ℕ):R)<=1 :=(by rw[div_le_one y];exact v);have t:((m-j:ℕ):R)*(dF m j:R) /
    (((n-j:ℕ):R)*(dF n j:R)) =
    (((m-j:ℕ):R)/((n-j:ℕ):R))*((dF m j:R)/(dF n j:R)):=by ring
   rw[t];exact mul_le_of_le_one_left (by positivity) u
  exact w.trans r
lemma w8 {m n:ℕ} (P:3<=m) (H:m<=n) (F:10^25<=m*n) {E:FN} (p:E⊆zE (m*n)) (r:E.card=zB (m*n)) (D:zA):8<=(L m n E D).card/\(1/225:R)*((m*n:ℕ):R)<=((L m n E D).card:R):=by
 have I:=aa P H F p r D;have Q:=I.2.2.1;have h1:((zC (L m n E D)).card:R)<=((L m n E D).card:R)+(m:R):=by{exact_mod_cast (by rw[ad F p r D];exact I.1:(zC (L m n E D)).card<=(L m n E D).card+m)};have S:=xT H F;have G:=yG F;have J:(1/225:R)*((m*n:ℕ):R)<=((L m n E D).card:R):=by{linarith only[Q,h1,S,G]};refine ⟨?_,J⟩;by_contra yw;have K:((L m n E D).card:R)<=7:=by{exact_mod_cast (by omega:(L m n E D).card<=7)};linarith only[J,G,K]
lemma wb {w t:ℕ} (K:4<=w) (G:4<=t) (_hwt:w<=t) {r:R} (E:0<=r) (J:r<=(w:R)-3):r^4/(t:R)^4<=(dF w 4:R)/(dF t 4:R):=by
 have D:∀ x:ℕ,4<=x->(dF x 4:R)=(x:R)*((x:R)-1)*((x:R)-2)*((x:R)-3):=λ x U=>by{have S:dF x 4=x*(x-1)*(x-2)*(x-3):=by{rw[show (4:ℕ)=3+1 by rfl,zX,show (3:ℕ)=2+1 by rfl,zX,show (2:ℕ)=1+1 by rfl,zX,wB];ring};rw[S];push_cast;rw[cast_sub (by omega),cast_sub (by omega),cast_sub (by omega)];push_cast;ring};have P:((w:R)-3)^4<=(dF w 4:R):=by{rw[D w K];have I:(0:R)<=(w:R)-3:=yA.mpr (nR (by omega:3<=w));exact ((by ring:((w:R)-3)^4=((w:R)-3)^2*((w:R)-3)^2).trans_le (mM (by nlinarith only[I]:((w:R)-3)^2<=(w:R)*((w:R)-3)) (by nlinarith only[I]:((w:R)-3)^2<=((w:R)-1)*((w:R)-2)) (x8 _) (by positivity))).trans_eq (by ring)};have L:(dF t 4:R)<=(t:R)^4:=by{rw[D t G];have F:(0:R)<=(t:R)-3:=yA.mpr (nR (by omega:3<=t));exact ((by ring:(t:R)*((t:R)-1)*((t:R)-2)*((t:R)-3)=((t:R)*((t:R)-1))*(((t:R)-2)*((t:R)-3))).trans_le (mM (by nlinarith only[F]:(t:R)*((t:R)-1)<=(t:R)^2) (by nlinarith only[F]:((t:R)-2)*((t:R)-3)<=(t:R)^2) (by nlinarith only[F]) (x8 _))).trans_eq (by ring)};have Q:=nP (xI G);have H:=yC (nP (by omega:0<t)) 4;exact (dR (pL E J 4) H.le).trans ((yK H Q).mpr (mM P L (cN _) (cN _)))
lemma w9 {m n:ℕ} (hN:10^25<=m*n) {F:FN} (p:F⊆zE (m*n)) (r:F.card=zB (m*n)) (D:zA) (y:ℕ) (K:4<=(L m n F D).card):let t:=L m n F D;let g:=zC t;let o:=E (m*n) F D;let w:Finset o:=UF (λ e=>Co y e.1);let i:(Pm m n)->Finset t:=λ u=>UF (λ v=>v.1∈gN m n u);let Z:(t ≃ o)->ℕ:=λ s=>(g.filter (λ u=>∀ v∈gN m n u,Co y (H s v))).card;let J:(Pm m n)->R:=λ u=>((dF w.card (i u).card:R)/((dF (t.card)) (i u).card:R));(∀ u∈g,(i u).card=(gN m n u).card)/\ (∀ s:t ≃ o,(Z s:R)=∑ u∈g,if ∀ v∈i u,s v∈w then (1:R) else 0)/\ (∀ u∈g,(∑ s:t ≃ o,if ∀ v∈i u,s v∈w then (1:R) else 0)=J u*((fc (t.card)):R))/\ ((∑ s:t ≃ o,(Z s:R))/((fc (t.card)):R)=∑ u∈g,J u):=by
 intro t g o w i Z J;have G:Fintype.card t=Fintype.card o:=by simp only[fK];exact ad hN p r D
 have z9:(0:R)<((fc (t.card)):R):=nP (yM _);have M:∀ u∈g,(i u).card=(gN m n u).card:=λ u hu=>card_bij (λ v _=>v.1) (λ v I=>(l.mp I).2) (λ _ _ _ _ he=>zO he) (λ v I=>⟨⟨v,(l.mp hu).2 I⟩,l.mpr ⟨O _,I⟩,rfl⟩);have W:∀ s:t ≃ o,(Z s:R)=∑ u∈g,if ∀ v∈i u,s v∈w then (1:R) else 0:=λ s=>by{dsimp[Z];rw[yI,cast_sum];refine a0 rfl (λ u hu=>?_);have P:gN m n u⊆t:=(l.mp hu).2;have U:(∀ v∈gN m n u,Co y (H s v))<->(∀ v∈i u,s v∈w):=⟨λ h v I=>l.mpr ⟨O _,by{have h1:=h v.1 (l.mp I).2;dsimp[H] at h1;split_ifs at h1;exact h1;exact absurd (v.2:v.1∈L m n F D) ‹_›}⟩,λ h v I=>by{have S:v∈t:=P I;have h2:=h ⟨v,S⟩ (l.mpr ⟨O _,I⟩);dsimp[H];split_ifs;exact (l.mp h2).2;exact absurd S ‹_›}⟩;have x9:(if ∀ v∈gN m n u,Co y (H s v) then (1:R) else 0)=(if ∀ v∈i u,s v∈w then (1:R) else 0):=by{by_cases h1:∀ v∈gN m n u,Co y (H s v);rw[if_pos h1,if_pos (U.mp h1)];rw[if_neg h1,if_neg (λ h2=>h1 (U.mpr h2))]};simpa only [cast_ite,cast_one,cast_zero] using x9};have Q:∀ u∈g,(∑ s:t ≃ o,if ∀ v∈i u,s v∈w then (1:R) else 0)=J u*((fc (t.card)):R):=λ u hu=>by
  rw[← sum_filter,am,nsmul_eq_mul,mul_one];have hc:=ay G (i u) w;rw[fK] at hc;have xd:((UF (λ s:t ≃ o=>∀ v∈i u,s v∈w)).card:R)=(dF w.card (i u).card:R)*((t.card-(i u).card).factorial:R):=by{exact_mod_cast hc};have z0:4<=t.card:=K;have Y:(i u).card<=t.card:=by have:=M u hu;have:=c4 u;dsimp[gN] at *;omega
  have zu:((t.card-(i u).card).factorial:R)*((dF (t.card)) (i u).card:R)=((fc (t.card)):R):=by{exact_mod_cast xU Y};have ze:(0:R)<((dF (t.card)) (i u).card:R):=nP (xI Y);rw[xd];dsimp[J];field_simp;nlinarith only[zu]
 refine ⟨M,W,Q,by rw[a0 rfl (λ s _=>W s),yE,a0 rfl Q,← yW,mul_div_cancel_right₀ _ z9.ne']⟩
private noncomputable def bT_box : PLift (
  ∀ {m n:ℕ} (_hm:3<=m) (_zt:m<=n) (_Y:10^25<=m*n) {I:FN} (_K:I⊆zE (m*n)) (_b:I.card=zB (m*n)) (D:zA) (y:ℕ),
  let r:=L m n I D;let j:=zC r;let k:=E (m*n) I D;let Z:(r ≃ k)->ℕ:=λ w =>(j.filter (λ u=>∀ v∈gN m n u,Co y (H w v))).card;let μ:R:=(∑ w:r ≃ k,(Z w:R))/((fc (r.card)):R);∑ w:r ≃ k,((Z w:R) - μ)^2<=16*μ*((fc (r.card)):R)) :=
  ⟨fun {m n} hm zt Y {I} K b D y => by
 intro r j k Z μ;have g:Fintype.card r=Fintype.card k:=by{simp only[fK];exact ad Y K b D};let J:R:=((fc (r.card)):R);have z0:Fintype.card (r ≃ k)=(fc (r.card)):=by{rw[Fintype.card_equiv (Fintype.equivOfCardEq g),fK]};have f:0<J:=nP (yM r.card);have y9:=(w8 hm zt Y K b D).1;obtain ⟨G,ze',c',W'⟩:=w9 Y K b D y (by omega);let p:Finset k:=UF (λ e=>Co y e.1);let o:(Pm m n)->Finset r:=λ u=>UF (λ v=>v.1∈gN m n u);let P:(Pm m n)->(r ≃ k)->Prop:=λ u w=>∀ v∈o u,w v∈p;let i:(Pm m n)->R:=λ u=>((dF p.card (o u).card:R)/((dF (r.card)) (o u).card:R));have ze:∀ w:r ≃ k,(Z w:R)=∑ u∈j,if P u w then (1:R) else 0:=ze';have c:∀ u∈j,(∑ w:r ≃ k,if P u w then (1:R) else 0)=i u*J:=c';have W:μ=∑ u∈j,i u:=W';have z9:∑ w:r ≃ k,((Z w:R)-μ)^2=(∑ w:r ≃ k,(Z w:R)^2)-J*μ^2:=by{rw[show ∑ w:r ≃ k,((Z w:R)-μ)^2=∑ w:r ≃ k,((Z w:R)^2-2*μ*(Z w:R)+μ^2) from a0 rfl (λ _ _=>by ring),xK,zU,← zF,am,yX,z0,nsmul_eq_mul,show ∑ w:r ≃ k,(Z w:R)=μ*J by{dsimp[μ,J];rw[div_mul_cancel₀ _ f.ne']}];ring};have z6:∑ w:r ≃ k,(Z w:R)^2=∑ t∈j,∑ s∈j,((UF (λ w:r ≃ k=>P t w/\P s w)).card:R):=by{have y1:∀ w:r ≃ k,(Z w:R)^2=∑ t∈j,∑ s∈j,(if P t w/\P s w then (1:R) else 0):=λ w=>by{rw[ze w,sq,yW];refine a0 rfl (λ t _=>by{rw[zF];exact a0 rfl (λ s _=>by{by_cases h1:P t w <;> by_cases h2:P s w <;> simp[h1,h2]})})};rw[a0 rfl (λ w _=>y1 w),yE];refine a0 rfl (λ t _=>by{rw[yE];refine a0 rfl (λ s _=>by{dsimp[UF];rw[yI,cast_sum];exact a0 rfl (λ w _=>by split_ifs <;> norm_num)})})};have z7:∀ t∈j,∀ s∈j,((UF (λ w:r ≃ k=>P t w/\P s w)).card:R)-i t*i s*J<=if ¬ Disjoint (gN m n t) (gN m n s) then i t*J else 0:=λ t B s A=>by{by_cases z2:Disjoint (gN m n t) (gN m n s);{rw[if_neg (not_not.mpr z2)];have zj:Disjoint (o t) (o s):=by{rw[X];intro v zn zm;exact X.mp z2 (l.mp zn).2 (l.mp zm).2};have z8:UF (λ w:r ≃ k=>P t w/\P s w)=UF (λ w:r ≃ k=>∀ v∈o t∪o s,w v∈p):=by{ext w;simp only[P,l,O,true_and,mU];exact ⟨λ ⟨S,h2⟩ v h=>h.elim (S v) (h2 v),λ h=>⟨λ v T=>h v (Or.inl T),λ v T=>h v (Or.inr T)⟩⟩};let Q:=(o t).card+(o s).card;have hc:=ay g (o t∪o s) p;rw[fK,yU zj] at hc;have F:Q<=r.card:=by{have h1:=(G t B).trans_le (c4 t);have h2:=(G s A).trans_le (c4 s);dsimp[r,Q,o] at *;omega};have M:((fc (r.card-Q)):R)*((dF (r.card)) Q:R)=J:=by{dsimp[J];exact_mod_cast xU F};have zk:=nP (xI F);have zy:p.card<=r.card:=(card_le_univ _).trans_eq (by rw[← g,fK]);have za:((UF (λ w:r ≃ k=>P t w/\P s w)).card:R)=((dF p.card Q:R)/((dF (r.card)) Q:R))*J:=by{rw[z8,show ((UF (λ w:r ≃ k=>∀ v∈o t∪o s,w v∈p)).card:R)=(dF p.card Q:R)*((fc (r.card-Q)):R) by exact_mod_cast hc];field_simp;nlinarith only[M]};rw[za];linarith only[V (bl zy F) f.le]};{rw[if_pos z2];have y0:UF (λ w:r ≃ k=>P t w/\P s w)⊆UF (λ w:r ≃ k=>P t w):=λ w zz=>l.mpr ⟨O _,(l.mp zz).2.1⟩;have y4:((UF (λ w:r ≃ k=>P t w)).card:R)=i t*J:=by{have S:=c t B;rw[← sum_filter,am,nsmul_eq_mul,mul_one] at S;exact S};linarith only[(nR (C y0):((UF (λ w:r ≃ k=>P t w/\P s w)).card:R)<=((UF (λ w:r ≃ k=>P t w)).card:R)),y4,(zR (zR (af (cN _) (cN _)) (af (cN _) (cN _))) (cN _):0<=i t*i s*J)]}};rw[z9,z6,show J*μ^2=∑ t∈j,∑ s∈j,i t*i s*J by{rw[W,sq,yW,zF];refine a0 rfl (λ t _=>by{rw[zF,zF];exact a0 rfl (λ s _=>by ring)})},← zU,a0 rfl (λ t _=>by rw[← zU])];have U:∀ t∈j,∑ s∈j,(if ¬ Disjoint (gN m n t) (gN m n s) then i t*J else 0)<=16*(i t*J):=λ t B=>by{rw[← sum_filter,am,nsmul_eq_mul];exact V (nR ((C λ s A=>l.mpr ⟨(l.mp (l.mp A).1).1,(l.mp A).2⟩).trans (two_hop_card_le_sixteen (l.mp B).1))) (zR (af (cN _) (cN _)) (cN _))};exact (sL (λ t B=>sL (λ s A=>z7 t B s A))).trans ((sL U).trans_eq (by rw[W,zF,yW];exact a0 rfl (λ t _=>by ring)))⟩
lemma bT {m n:ℕ} (hm:3<=m) (zt:m<=n) (Y:10^25<=m*n) {I:FN} (K:I⊆zE (m*n)) (b:I.card=zB (m*n)) (D:zA) (y:ℕ) : let r:=L m n I D;let j:=zC r;let k:=E (m*n) I D;let Z:(r ≃ k)->ℕ:=λ w =>(j.filter (λ u=>∀ v∈gN m n u,Co y (H w v))).card;let μ:R:=(∑ w:r ≃ k,(Z w:R))/((fc (r.card)):R);∑ w:r ≃ k,((Z w:R) - μ)^2<=16*μ*((fc (r.card)):R) := @bT_box.down m n hm zt Y I K b D y
lemma bZ {m n:ℕ} (hm:3<=m) (zj:m<=n) (b:10^25<=m*n) {W P:FN} (_hO_sub:W⊆zJ (m*n)) (_hO_card:W.card=zB (m*n)) (p:P⊆zE (m*n)) (r:P.card=zB (m*n)) {D A:zA} (ym:a8 A D=true) {y:ℕ} (hy:y∈I (m*n) W A) :let t:=L m n P D;let g:=zC t;let o:=E (m*n) P D;let Z:(t ≃ o)->ℕ:=λ s=>(g.filter (λ u=>∀ v∈gN m n u,Co y (H s v))).card;let μ:R:=(∑ s:t ≃ o,(Z s:R))/((fc (t.card)):R);(974/1000:R)^4*(∏ q∈pF y,(1-1/(q:R)))^4*(g.card:R)<=μ:=by
 intro t g o Z μ;let N:=m*n;have G:Fintype.card t=Fintype.card o:=by simp only[fK];exact ad b p r D
 have Q:=w8 hm zj b p r D;have U:4<=t.card:=by have:=Q.1;dsimp[t];omega
 obtain ⟨M,_,_,ya⟩:=w9 b p r D y U;let w:Finset o:=UF (λ e=>Co y e.1);let j:=pF y;obtain ⟨zd,zp⟩:=w7 hy;have z1:=mO.mp zd;have zg:∀ q∈j,q.Prime:=λ q hq=>pM (l.mp hq).1;have f:∀ q∈j,11<=q:=λ q hq=>(l.mp hq).2;have K:∏ q∈j,q<=N^4:=((prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)|>le_of_dvd z1.1).trans (z1.2.1.trans (Nat.le_self_pow (by decide) N));obtain ⟨y4,y2,zz,zl,zb⟩:=xS b false p r D;have Y:=aI b zg f K false D zz zl zb;rw[← (by simpa using y2:o=J N false D \ y4)] at Y;have ys:(o.filter (λ e=>∀ q∈j,¬ q ∣ e)).card<=w.card:=by{rw[show (o.filter (λ e=>∀ q∈j,¬ q ∣ e)).card=(UF (λ e:o=>∀ q∈j,¬ q ∣ e.1)).card from card_bij (λ e he=>⟨e,(l.mp he).1⟩) (λ e he=>l.mpr ⟨O _,(l.mp he).2⟩) (λ _ _ _ _ h=>congrArg Subtype.val h) (λ e he=>⟨e.1,l.mpr ⟨e.2,(l.mp he).2⟩,rfl⟩)];exact C λ e he=>l.mpr ⟨O _,let ⟨zw,zv⟩:=xR e.2;(b6 zd zw (by rw[zp,zv];exact ym)).mpr (l.mp he).2⟩};have z4:(975/1000:R)*(∏ q∈j,(1-1/(q:R)))*(t.card:R)<=(w.card:R):=by rw[← ad b p r D] at Y;exact Y.trans (nR ys)
 let k:R:=∏ q∈j,(1-1/(q:R));have T:=nP (zD (by positivity) b);have z3:0<=k:=aB λ q hq=>by{have:=f q hq;have x7:=nP (by omega:0<q);rw[yA,div_le_one x7];exact_mod_cast (by omega:1<=q)};have F:(4*10^7:R)<=(975/1000:R)*k*(t.card:R):=by{have xc:(1/((N:R)/10^10))*((1/225:R)*(N:R))=(1/225:R)*10^10:=by{dsimp[N];field_simp [T.ne']};linarith only[(xc ▸ mM (w1 b zg f K) Q.2 (zR (by norm_num) T.le) z3:(1/225:R)*10^10<=k*(t.card:R))]};have x3:(974/1000:R)*k*(t.card:R)<=(w.card:R)-3:=by{linarith only[z4,F]};have S:4<=w.card:=by by_contra yw;have:(w.card:R)<=3:=by{exact_mod_cast (by omega:w.card<=3)};linarith only[z4,F,this]
 have y1:w.card<=t.card:=(card_le_univ _).trans_eq (by rw[← G,fK]);have zm:(974/1000:R)^4*k^4<=((dF w.card 4:R)/((dF (t.card)) 4:R)):=by{have h1:=wb S U y1 (zR (zR (by norm_num) z3) (nP (by omega:0<t.card)).le) x3;rw[mul_pow,show ((974/1000:R)*k)^4*(t.card:R)^4=((974/1000:R)*k*(t.card:R))^4 by ring] at h1;have h2:(0:R)<(t.card:R)^4:=yC (nP (by omega:0<t.card)) 4;exact (by field_simp:(974/1000:R)^4*k^4=(((974/1000:R)*k*(t.card:R))^4)/(t.card:R)^4).trans_le h1};exact ((by{rw[am,nsmul_eq_mul];ring}:(974/1000:R)^4*k^4*(g.card:R)=∑ _u∈g,(974/1000:R)^4*k^4).trans_le (sL λ u hu=>zm.trans (aV y1 (by rw[M u hu];exact c4 u) U))).trans_eq ya.symm
lemma bq {α w:Type*} [zP w] (s:Finset α) (f:α->w) (g:w->R) (D:∀ b,0<=g b):∑ b∈s.image f,g b<=∑ a∈s,g (f a):=by
 induction s using induction_on with
 | empty=>simp
 | insert a s ha ih =>{rw[Finset.image_insert,sum_insert ha];by_cases y:f a∈s.image f;{rw[insert_eq_of_mem y];linarith only[ih,D (f a)]};{rw[sum_insert y];linarith only[ih]}}
lemma bK (k:ℕ):∑ j∈range (k+1),(100/81:R)^j<=(100/19:R)*(100/81:R)^k:=by
 induction k with
 | zero=>simp;norm_num
 | succ k ih =>{rw[sum_range_succ,pow_succ];have y:0<=(100/81:R)^k :=(by positivity);linarith only[ih,y]}
lemma bs {p:Type} [Fintype p] [zP p] (v:FN) (Q:(0:R)<(v.card:R)) (Z:ℕ->p->ℕ) (u:ℕ->R) (w t:R) (B:0<w) (c:0<t) (G:∀ y∈v,∑ r:p,((Z y r:R)-u y)^2<=16*u y*(Fintype.card p:R)):((UF (λ r:p=>(1/100:R)*t*(v.card:R)<((v.filter (λ y=>(10/9:R)*t*w<=u y/\(Z y r:R)<(9/10:R)*u y)).card:R))).card:R)<=(144000/(t^2*w))*(Fintype.card p:R):=by
 let k:=UF (λ r:p=>(1/100:R)*t*(v.card:R)<((v.filter (λ y=>(10/9:R)*t*w<=u y/\(Z y r:R)<(9/10:R)*u y)).card:R));let s:=v.filter (λ y=>(10/9:R)*t*w<=u y);have D:∀ y∈s,((UF (λ r:p=>(Z y r:R)<(9/10:R)*u y)).card:R)<=(1440/(t*w))*(Fintype.card p:R):=λ y E=>by{have S:=(l.mp E).1;have g:=(l.mp E).2;have i:=zD (by positivity) g;let o:=UF (λ r:p=>(Z y r:R)<(9/10:R)*u y);have b:(o.card:R)*((1/100:R)*(u y)^2)<=16*u y*(Fintype.card p:R):=by{rw[show (o.card:R)*((1/100:R)*(u y)^2)=∑ _∈o,(1/100:R)*(u y)^2 by{rw[am,nsmul_eq_mul]}];exact (sL λ r F=>by{have T:=pL (by positivity) (by linarith only[(l.mp F).2]:(1/10:R)*u y<=u y-(Z y r:R)) 2;linarith only[T,show ((1/10:R)*u y)^2=(1/100:R)*(u y)^2 by ring,show (u y-(Z y r:R))^2=((Z y r:R)-u y)^2 by ring]}).trans ((zY (sU _) (λ _ _ _=>x8 _)).trans (G y S))};have h1:(o.card:R)*(t*w)<=1440*(Fintype.card p:R):=by{have h2:=z (by nlinarith only[g,i]:(1/100:R)*((10/9:R)*t*w)*u y<=(1/100:R)*(u y)^2) (cN o.card);linarith only[le_of_mul_le_mul_right (by linarith only[h2,b]:(o.card:R)*((1/90:R)*(t*w))*u y<=16*(Fintype.card p:R)*u y) i]};have j:=zS c B;exact ((by rw[mul_div_cancel_right₀ _ j.ne']:(o.card:R)=((o.card:R)*(t*w))/(t*w)).trans_le (dR h1 j.le)).trans_eq (by ring)};have P:(k.card:R)*((1/100:R)*t*(v.card:R))<=∑ r∈k,∑ y∈s,(if (Z y r:R)<(9/10:R)*u y then (1:R) else 0):=(by{rw[am,nsmul_eq_mul]}:(k.card:R)*((1/100:R)*t*(v.card:R))=∑ _∈k,(1/100:R)*t*(v.card:R)).trans_le ((sL (λ r F=>(l.mp F).2.le)).trans_eq (a0 rfl (λ r _=>by{have K:v.filter (λ y=>(10/9:R)*t*w<=u y/\(Z y r:R)<(9/10:R)*u y)=s.filter (λ y=>(Z y r:R)<(9/10:R)*u y):=by{ext y;simp only[s,l,and_assoc]};rw[K,yI,cast_sum];simp only[cast_ite,cast_one,cast_zero]})));have M:∑ r∈k,∑ y∈s,(if (Z y r:R)<(9/10:R)*u y then (1:R) else 0)<=(v.card:R)*(1440/(t*w))*(Fintype.card p:R):=yE.trans_le ((sL (λ y _=>zY (sU _) (λ _ _ _=>by split_ifs <;> norm_num))).trans ((a0 rfl (λ y _=>by{rw[yI,cast_sum];simp only[cast_ite,cast_one,cast_zero]}):∑ y∈s,∑ r:p,(if (Z y r:R)<(9/10:R)*u y then (1:R) else 0)=∑ y∈s,((UF (λ r:p=>(Z y r:R)<(9/10:R)*u y)).card:R)).trans_le ((sL D).trans (by rw[am,nsmul_eq_mul,mul_assoc];exact V (nR (C (filter_subset _ _))) (by positivity)))));have h:=P.trans M;have f:0<(1/100:R)*t*(v.card:R):=by{positivity};rw[← lD f] at h;exact h.trans_eq (by field_simp;ring)
lemma bU {N:ℕ} (D:10^25<=N) {u:R} (g:(1/220:R)*(N:R)<=u):33000000<((zB N:R)/(N:R))^2*u:=by
 have w:=nP (zD (by norm_num:0<10^25) D);let x:=log (N:R);have y:0<x:=by{linarith only[zN D]};have e:=pow_div_factorial_le_exp x y.le 6;rw[exp_log w,show ((fc (6:ℕ)):R)=720 by norm_num] at e;have o:x^6<=720*(N:R):=by{linarith only[e]};let v:R:=33000000*220*45^2;have j:v^3*720<(N:R)^2:=by{have f:=yG D;have b:v^3*720<(10^25:R)^2:=by{dsimp[v];norm_num};nlinarith only[b,f]};have h:(v*x^2)^3<(N:R)^3:=((by ring:(v*x^2)^3=v^3*x^6).trans_le (z o (by positivity))).trans_lt (((by ring:v^3*(720*(N:R))=(v^3*720)*(N:R)).trans_lt (mul_lt_mul_of_pos_right j w)).trans_eq (by ring));have t:v*x^2<(N:R):=by{by_contra F;linarith only[pL w.le (by linarith only[F]:(N:R)<=v*x^2) 3,h]};have p:1/(45*x)<=(zB N:R)/(N:R):=by{rw[yK (zS (by norm_num) y) w];have B:=(zV D).1;rw[dV (zS (by norm_num) y)] at B;linarith only[B]};have s:1/(45^2*x^2)<=((zB N:R)/(N:R))^2:=by{linarith only[pL (af (by norm_num) (zS (by norm_num) y).le) p 2,show (1/(45*x))^2=1/(45^2*x^2) by ring]};have G:(33000000:R)<(1/(45^2*x^2))*((1/220:R)*(N:R)):=by{rw[show (1/(45^2*x^2))*((1/220:R)*(N:R))=(N:R)/(220*45^2*x^2) by ring,wD (zS (by norm_num) (yC y 2))];dsimp[v] at t;linarith only[t]};linarith only[G,mM s g (zR (by norm_num) w.le) (x8 _)]
lemma bD (y:ℕ) (f s:R) (w:(9/10:R)^(y+1)<=f) (o:s<1/2):let v:Finset R:=insert (f/2) ((range (y+1)).image (λ j=>(1/2:R)*(9/10:R)^j));∃ t∈v,s<=t/\(t=f/2\/(9/10:R)*t<=s):=by
 intro v;by_cases u:s<=f/2;{exact ⟨f/2,mem_insert_self _ _,u,Or.inl rfl⟩};let i:=(range (y+1)).filter (λ j=>s<(1/2:R)*(9/10:R)^j);have k:0∈i:=l.mpr ⟨ae.mpr (Nat.zero_lt_succ y),by{rw[pow_zero,mul_one];exact o}⟩;let j:=i.max' ⟨0,k⟩;have r:=max'_mem i ⟨0,k⟩;have b:j<=y:=by{have:=ae.mp (l.mp r).1;omega};have p:(1/2:R)*(9/10:R)^(j+1)<=s:=by{by_cases D:j<y <;>[{by_contra A;have:=Finset.le_max' i (j+1) (l.mpr ⟨ae.mpr (by omega),by linarith only[A]⟩);omega};{rw[show j=y by omega];linarith only[w,u]}]};refine ⟨(1/2:R)*(9/10:R)^j,mem_insert_of_mem (aH.mpr ⟨j,ae.mpr (by omega),rfl⟩),(l.mp r).2.le,Or.inr ?_⟩;rw[show (9/10:R)*((1/2:R)*(9/10:R)^j)=(1/2:R)*(9/10:R)^(j+1) by ring];exact p
lemma bE {N:ℕ} (f:10^25<=N) {w:FN} (t:w⊆zJ N) (o:w.card=zB N) (A:zA):∑ y∈I N w A,ah y<=(252/100:R)*((I N w A).card:R):=by
 have v:∃ j:FN,I N w A=J N true A \ j /\
  j⊆J N true A/\j.card<=zB N/\(A≠f3->j=∅):=by
  by_cases i:A=f3
  . refine ⟨w,?_,?_,?_,λ h=>absurd i h⟩
    {dsimp[I];rw[if_pos i]};{intro y g;exact l.mpr ⟨(l.mp (t g)).1,i ▸ xE f (t g)⟩}
    . exact o.le
  {refine ⟨∅,?_,empty_subset _,by simp,λ _=>rfl⟩;dsimp[I];rw[if_neg i,sdiff_empty]}
 rcases v with ⟨j,k,p,r,u⟩;have s:=be f true A p r u;rwa[← k] at s
lemma bh (v k:FN) (G:k⊆v) (j:(0:R)<(v.card:R)) (K:ℕ->R) (o:ℕ->ℕ) (w p ε t:R) (c:0<w) (b:0<ε) (u:0<t) (J:t<=1/2) (i:ε<(k.card:R)/(v.card:R)) (L:(k.card:R)/(v.card:R)-ε<=t) (I:t=ε/2\/(9/10:R)*t<=(k.card:R)/(v.card:R)-ε) (U:p/w<(k.card:R)/(v.card:R)-ε) (zm:∀ y∈k,(o y:R)<=p) (M:¬ ((1/100:R)*t*(v.card:R)<((v.filter (λ y=>(10/9:R)*t*w<=K y/\(o y:R)<(9/10:R)*K y)).card:R))) (zf:∀ y∈k,(974/1000:R)^4*(∏ q∈pF (y),(1-1/(q:R)))^4*w<=K y) (P:∑ y∈v,ah y<=(252/100:R)*(v.card:R)):False:=by
 let δ:R:=(k.card:R)/(v.card:R);let r:=k.filter (λ y=>K y<(10/9:R)*t*w);let e:=k.filter (λ y=>(10/9:R)*t*w<=K y);have z7:(k.card:R)=(r.card:R)+(e.card:R):=by{exact_mod_cast (by{rw[← yU (by rw[X];intro y h1 h2;linarith only[(l.mp h1).2,(l.mp h2).2])];congr 1;ext y;simp only[r,e,mU,l];exact ⟨λ D=>by{by_cases h:K y<(10/9:R)*t*w <;>[exact Or.inl ⟨D,h⟩;exact Or.inr ⟨D,le_of_not_gt h⟩]},λ h=>h.elim (·.1) (·.1)⟩}:k.card=r.card+e.card)};have Y:(e.card:R)<=(1/100:R)*t*(v.card:R):=(nR (C (λ y D=>by{rcases l.mp D with ⟨H,F⟩;have B:p<(δ-ε)*w:=by{rwa[y_ c] at U};have zx:=V L c.le;exact l.mpr ⟨G H,F,by linarith only[zm y H,B,zx,F]⟩}:e⊆v.filter (λ y=>(10/9:R)*t*w<=K y/\(o y:R)<(9/10:R)*K y)))).trans (le_of_not_gt M);have W:(r.card:R)<=(75/100:R)*t*(v.card:R):=by{have Q:∀ y∈r,(((974/1000:R)^4)/((10/9:R)*t))^4<=ah y:=λ y D=>by{rcases l.mp D with ⟨H,ze⟩;let Z:=∏ q∈pF (y),(1-1/(q:R));have A:0<Z:=prod_pos λ q hq=>by{have hq':=hq;dsimp[Z,pF] at hq';have:=(l.mp hq').2;have zb:=nP (by omega:0<q);rw[sub_pos,div_lt_one zb];exact_mod_cast (by omega:1<q)};have g:=zS (by norm_num:(0:R)<10/9) u;have E:=yC A 4;have S:((974/1000:R)^4)/((10/9:R)*t)<=Z⁻¹^4:=by{rw[dV g,inv_pow];have h1:=V (le_of_mul_le_mul_right ((zf y H).trans ze.le) c) (inv_nonneg.mpr E.le);rwa[mul_assoc,mul_inv_cancel₀ E.ne',mul_one,mul_comm ((10/9:R)*t)] at h1};exact (by{dsimp[Z,ah];rw[← prod_inv_distrib,← pow_mul,prod_pow]}:(Z⁻¹^4)^4=ah y) ▸ pL (af (by norm_num) g.le) S 4};have f:(r.card:R)*(((974/1000:R)^4)/((10/9:R)*t))^4<=(252/100:R)*(v.card:R):=(by{rw[am,nsmul_eq_mul]}:(r.card:R)*(((974/1000:R)^4)/((10/9:R)*t))^4=∑ _y∈r,(((974/1000:R)^4)/((10/9:R)*t))^4).trans_le ((sL Q).trans ((zY ((filter_subset _ _).trans G) (λ y _ _=>bM y)).trans P));have zd:(r.card:R)<=(252/100:R)*((10/9:R)^4*t^4/(974/1000:R)^16)*(v.card:R):=by{rw[← lD (yC (yV (by norm_num) (zS (by norm_num) u)) 4)] at f;exact f.trans_eq (by field_simp)};have zu:t^4<=(1/8:R)*t:=((by ring:t^4=t^3*t).trans_le (V (pL u.le J 3) u.le)).trans_eq (by norm_num);have zt:(252/100:R)*((10/9:R)^4*t^4/(974/1000:R)^16)<=(75/100:R)*t:=((by ring:(252/100:R)*((10/9:R)^4*t^4/(974/1000:R)^16)=(252/100:R)*(10/9:R)^4/(974/1000:R)^16*t^4).trans_le (z zu (by positivity))).trans ((by ring:(252/100:R)*(10/9:R)^4/(974/1000:R)^16*((1/8:R)*t)=(252/100:R)*((10/9:R)^4*(1/8:R)/(974/1000:R)^16)*t).trans_le (V (by norm_num) u.le));exact zd.trans (V zt j.le)};have z9:(80/100:R)*t<δ:=I.elim (λ h=>by{subst h;linarith only[i,b]}) (λ zy=>by linarith only[zy,b,u]);have zl:δ*(v.card:R)=(k.card:R):=by{dsimp[δ];rw[div_mul_cancel₀ _ j.ne']};nlinarith only[(by linarith only[z7,W,Y]:(k.card:R)<=(76/100:R)*t*(v.card:R)),mul_lt_mul_of_pos_right z9 j,zl,u,j]
lemma bi {y α u:Type*} [Fintype y] [zP y] [zP α] [zP u] (r:Finset α) (s:Finset u) (F:α->u->Finset y) (t:(r.biUnion (λ a=>s.biUnion (λ b=>F a b))).card < (univ:Finset y).card):∃ v:y,∀ a∈r,∀ b∈s,v∉F a b:=by
 obtain ⟨v,_,w⟩:=Finset.exists_mem_notMem_of_card_lt_card t;refine ⟨v,λ a ha b hb D=>w ?_⟩;exact ab.mpr ⟨a,ha,ab.mpr ⟨b,hb,D⟩⟩
lemma bR {m n:ℕ} {F:FN} {D:zA} (w:L m n F D ≃ E (m*n) F D) {s:FN} {y:ℕ} (r:y∈s):(((zC (L m n F D)).filter (λ u =>∀ v∈gN m n u,Co y (H w v))).card:R) <= ((ac w s).card:R):=by
 exact_mod_cast (C (λ u hu=>by
  rcases l.mp hu with ⟨p,t⟩
  exact l.mpr ⟨p,y,r,t⟩))
set_option maxHeartbeats 400000 in
private noncomputable def bo_box : PLift (
  ∀ {m n:ℕ} (_hm:3<=m) (_y8:m<=n) (_Y:10^25<=m*n) {p J:FN} (_G:p⊆zJ (m*n)) (_b:p.card=zB (m*n)) (_P:J⊆zE (m*n)) (_B:J.card=zB (m*n)) (D:zA),
  ∃ o:L m n J D ≃ E (m*n) J D,∀ A:zA,a8 A D=true->∀ z5⊆I (m*n) p A,((ac o z5).card:R)/((zC (L m n J D)).card:R)>=(z5.card:R)/((I (m*n) p A).card:R)-(zB (m*n):R)/((m*n:ℕ):R)) :=
  ⟨fun {m n} hm y8 Y {p J} G b P B D => by
 let N:=m*n;let f:=L m n J D;let i:=zC f;let z7:=E N J D;have c:Fintype.card (f ≃ z7)=(fc (f.card)):=by{rw[Fintype.card_equiv (Fintype.equivOfCardEq (by{simp only[fK];exact ad Y P B D}:Fintype.card f=Fintype.card z7)),fK]};have zk:=nP (yM f.card);have y5:=aa hm y8 Y P B D;have M:=nP (zD (by positivity) Y);have ze:(0:R)<(i.card:R):=by{linarith only[y5.2.2.1,M]};let e:R:=(zB N:R)/(N:R);have zj:=zV Y;have yf:=zN Y;have k:=yV (zD (yV M (by linarith only[yf])) zj.1) M;have z1:e<1:=by{have y9:(zB N:R)<=(N:R)/2280:=zj.2.trans (dL M.le (by norm_num) (by nlinarith only[yf]));dsimp[e];rw[div_lt_one M];linarith only[y9,M]};obtain ⟨K,hK⟩:=exists_pow_lt_of_lt_one k (by norm_num:(9/10:R)<1);let z6:=(range K).filter (λ j=>e<(9/10:R)^j);have y6:0∈z6:=l.mpr ⟨ae.mpr (by{by_contra hK0;have:K=0:=by{omega};subst this;rw[pow_zero] at hK;linarith only[hK,z1]}),by{rw[pow_zero];exact z1}⟩;let w:=z6.max' ⟨0,y6⟩;have z9:=(l.mp (max'_mem z6 ⟨0,y6⟩)).2;have z3:(9/10:R)^(w+1)<=e:=by{have yh:=ae.mp (l.mp (max'_mem z6 ⟨0,y6⟩)).1;by_cases yg:w+1<K <;>[{by_contra yn;have:=Finset.le_max' z6 (w+1) (l.mpr ⟨ae.mpr yg,by linarith only[yn]⟩);omega};{rw[show w+1=K by omega];exact hK.le}]};let φ:ℕ->R:=λ j=>(1/2:R)*(9/10:R)^j;let r:Finset R:=insert (e/2) ((range (w+1)).image φ);have z2:∀ t∈r,e/2<=t/\t<=1/2:=λ t ht=>by{rcases mI.mp ht with rfl | z8 <;>[exact ⟨le_rfl,by linarith only[z1]⟩;{rcases aH.mp z8 with ⟨j,hj,rfl⟩;have yd:j<=w:=by{have:=ae.mp hj;omega};have zy:=(pow_le_one₀ (by norm_num) (by norm_num):(9/10:R)^j<=1);have zx:=pow_le_pow_of_le_one (by norm_num) (by norm_num:(9/10:R)<=1) yd;constructor <;> dsimp[φ] <;> linarith only[z9,zy,zx]}]};let Z:ℕ->(f ≃ z7)->ℕ:=λ y o=>(i.filter (λ u=>∀ v∈gN m n u,Co y (H o v))).card;let μ:ℕ->R:=λ y=>(∑ o:f ≃ z7,(Z y o:R))/((fc (f.card)):R);let Q:zA->R->Finset (f ≃ z7):=λ A t=>UF (λ o:f ≃ z7=>(1/100:R)*t*((I N p A).card:R)<(((I N p A).filter (λ y=>(10/9:R)*t*(i.card:R)<=μ y/\(Z y o:R)<(9/10:R)*μ y)).card:R));have zn:∀ A:zA,∀ t∈r,((Q A t).card:R)<=(144000/(t^2*(i.card:R)))*((fc (f.card)):R):=λ A t ht=>by{have h:=bs (I N p A) (nP (au G b Y A)) Z μ (i.card:R) t ze (by linarith only[(z2 t ht).1,k]) (λ y _=>by{rw[c];exact bT hm y8 Y P B D y});rwa[c] at h};have zd:∑ t∈r,(1:R)/t^2<=26/e^2:=by{have h1:∑ t∈r,(1:R)/t^2<=(1:R)/(e/2)^2+∑ t∈(range (w+1)).image φ,(1:R)/t^2:=by{dsimp[r];by_cases z8:e/2∈(range (w+1)).image φ <;>[{rw[insert_eq_of_mem z8];linarith only[show (0:R)<=1/(e/2)^2 by positivity]};rw[sum_insert z8]]};have h3:∑ j∈range (w+1),(1:R)/(φ j)^2=4*∑ j∈range (w+1),(100/81:R)^j:=by{rw[zF];exact a0 rfl (λ j _=>by{have yc:((9/10:R)^j)^2=(81/100:R)^j:=by{rw[← pow_mul,mul_comm,pow_mul];norm_num};dsimp[φ];rw[mul_pow,yc,show (100/81:R)=(81/100:R)⁻¹ by norm_num,inv_pow];field_simp;ring})};have h5:(100/81:R)^w<=1/e^2:=by{rw[show (100/81:R)^w=(((9/10:R)^w)^2)⁻¹ by rw[show (100/81:R)=((9/10:R)^2)⁻¹ by norm_num,inv_pow,← pow_mul,← pow_mul,mul_comm 2 w],one_div];exact yO (yC k 2) (pL k.le z9.le 2)};linarith only[h1,bq (range (w+1)) φ (λ t=>(1:R)/t^2) (λ _=>by positivity),h3,bK w,h5,(by positivity:0<=1/e^2),show (1:R)/(e/2)^2=4/e^2 by ring,show 4*((100/19:R)*(1/e^2))+4/e^2=(476/19:R)*(1/e^2) by ring,show (26:R)/e^2=(26:R)*(1/e^2) by ring,show (0:R)<=4*(100/19:R) by norm_num]};let g:=UF (λ A:zA=>a8 A D=true);let S:=g.biUnion (λ A=>r.biUnion (λ t=>Q A t));have zh:S.card<(univ:Finset (f ≃ z7)).card:=by{have h1:=((nR (show S.card<=∑ A∈g,∑ t∈r,(Q A t).card from card_biUnion_le.trans (sL (λ _ _=>card_biUnion_le)))).trans_eq (by push_cast;rfl)).trans (sL (λ A _=>sL (λ t ht=>zn A t ht)));have h3:∑ t∈r,(144000/(t^2*(i.card:R)))*((fc (f.card)):R)=(144000/(i.card:R)*((fc (f.card)):R))*∑ t∈r,(1:R)/t^2:=by{rw[zF];exact a0 rfl (λ _ _=>by ring)};have h3b:∑ _A∈g,∑ t∈r,(144000/(t^2*(i.card:R)))*((fc (f.card)):R)<=8*((144000/(i.card:R)*((fc (f.card)):R))*(26/e^2)):=by{rw[am,nsmul_eq_mul,h3];exact mM (by exact_mod_cast (card_le_univ _).trans_eq (by decide:Fintype.card zA=8):(g.card:R)<=8) (z zd (by positivity)) (by positivity) (by positivity)};have zs:29952000/(e^2*(i.card:R))<1:=by{rw[div_lt_one (zS (yC k 2) ze)];linarith only[bU Y y5.2.2.1]};rw[yX,c];exact_mod_cast (by linarith only[(by{exact (h1.trans h3b).trans_eq (by ring)}:(S.card:R)<=(29952000/(e^2*(i.card:R)))*((fc (f.card)):R)),mul_lt_mul_of_pos_right zs zk]:(S.card:R)<((fc (f.card)):R))};obtain ⟨o,za⟩:=bi g r Q zh;refine ⟨o,λ A W z5 U=>?_⟩;have T:=nP (au G b Y A);let δ:R:=(z5.card:R)/((I N p A).card:R);by_cases F:1/2<=δ;{have hx:=bL hm y8 Y G b P B W o U (by dsimp[δ] at F;rwa[lD T] at F);change δ<=((ac o z5).card:R)/(i.card:R) at hx;change ((ac o z5).card:R)/(i.card:R)>=δ-e;linarith only[hx,k]};by_cases zf:δ<=e;{change ((ac o z5).card:R)/(i.card:R)>=δ-e;have yk:=af (cN (ac o z5).card) (cN i.card);linarith only[zf,yk]};by_contra y3;have zz:((ac o z5).card:R)/(i.card:R)<δ-e:=lt_of_not_ge y3;let s:R:=δ-e;rcases bD w e s z3 (by linarith only[F,k]) with ⟨t,zp,zg,zu⟩;exact bh (I N p A) z5 U T μ (λ y=>Z y o) (i.card:R) ((ac o z5).card:R) e t ze k (by linarith only[zf,zg]) (z2 t zp).2 (by linarith only[zf]) zg zu zz (λ y hyT=>bR o hyT) (λ ym=>za A (l.mpr ⟨O _,W⟩) t zp (l.mpr ⟨O _,ym⟩)) (λ y hyT=>bZ hm y8 Y G b P B W (U hyT)) (bE Y G b A)⟩
lemma bo {m n:ℕ} (hm:3<=m) (y8:m<=n) (Y:10^25<=m*n) {p J:FN} (G:p⊆zJ (m*n)) (b:p.card=zB (m*n)) (P:J⊆zE (m*n)) (B:J.card=zB (m*n)) (D:zA) : ∃ o:L m n J D ≃ E (m*n) J D,∀ A:zA,a8 A D=true->∀ z5⊆I (m*n) p A,((ac o z5).card:R)/((zC (L m n J D)).card:R)>=(z5.card:R)/((I (m*n) p A).card:R)-(zB (m*n):R)/((m*n:ℕ):R) := @bo_box.down m n hm y8 Y p J G b P B D
lemma bV {m n:ℕ} (g:10^25<=m*n) {E:FN} (t:E⊆zE (m*n)) (w:E.card=zB (m*n)):a4 m n∪univ.biUnion (L m n E)=Vs m n:=by
 have o:=az g t w;have y:(a4 m n).card=zB (m*n):=by{dsimp[a4];rw[yY (zero_le _) (by rw[card_V_set];omega),Nat.sub_zero]};have k:a4 m n∪univ.biUnion (L m n E)⊆Vs m n:=union_subset (yL _ _ _ _) (Finset.biUnion_subset.mpr (λ D _=>yL _ _ _ _));have s:Disjoint (a4 m n) (univ.biUnion (L m n E)):=by{rw[X];intro v j i;rcases ab.mp i with ⟨D,_,h⟩;exact X.mp (ap m n E D) j h};have r:(a4 m n∪univ.biUnion (L m n E)).card=(Vs m n).card:=by{rw[yU s,yF (λ _ _ _ _ F=>aO F),y,a0 rfl (λ D _=>ad g t w D),o,card_V_set]};exact Finset.eq_of_subset_of_card_le k (le_of_eq r.symm)
private noncomputable def b9_box : PLift (
  ∀ {m n:ℕ} (_hm:3<=m) (_zj:m<=n) (_F:10^25<=m*n) (G:Vs m n ≃ eL (m*n)) {w H:FN} (_s:w⊆zJ (m*n)) (_j:w.card=zB (m*n)) (_c:H⊆zE (m*n)) (_i:H.card=zB (m*n)) (_z4:∀ v∈a4 m n,zL G v∈zE (m*n)) (_zs:∀ D A:zA,a8 A D=true->∀ x5⊆I (m*n) w A,((zM G x5∩zC (L m n H D)).card:R)/((zC (L m n H D)).card:R)>=(x5.card:R)/((I (m*n) w A).card:R)-(zB (m*n):R)/((m*n:ℕ):R)),
  ∀ T⊆oL (m*n),T.card<=(zM G T).card) :=
  ⟨fun {m n} hm zj F G {w H} s j c i z4 zs => by
 intro T Q;by_cases y7:T=∅;{subst y7;simp};by_cases z5:(T∩w).Nonempty;{exact wR hm zj F G s j Q z5};let N:=m*n;let LD:=L m n H;let K:=λ D=>zC (LD D);let J:=I N w;let e:R:=(zB N:R)/(N:R);have z8:=xv hm zj F;have W:=nP (zD (by positivity) F);have p:=af (cN (zB N)) W.le;have K0:=aa hm zj F c i;have P:T⊆oL N \ w:=λ y Y=>a7.mpr ⟨Q Y,X.mp (Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp z5)) Y⟩;have y1:e<=1:=by{dsimp[e];rw[div_le_one W];exact (zV F).2.trans (div_le_self W.le (by linarith [zN F]))};let t:zA->FN:=λ A=>T∩J A;let b:zA->R:=λ A=>((t A).card:R)/((J A).card:R);have z0:T.card=∑ A:zA,(t A).card:=by{rw[← show univ.biUnion t=T by{ext y;simp only[t,ab,O,true_and,mem_inter];exact ⟨λ ⟨_,U,_⟩=>U,λ U=>let ⟨A,_,xa⟩:=ab.mp (aR F s ▸ P U);⟨A,U,xa⟩⟩},yF];exact λ _ _ _ _ S=>(bb S).mono zW zW};have k:∀ A,0<=b A/\b A<=1:=λ A=>⟨by positivity,(div_le_one (nP (au s j F A))).mpr (nR (C zW))⟩;let f:zA->R:=λ D=>max 0 (Finset.sup' ((univ:Finset zA).filter (λ A=>a8 A D=true)) ⟨f3,l.mpr ⟨O _,aM D⟩⟩ (λ A=>b A-e));have z2:∀ D,0<=f D/\f D<=1:=λ D=>⟨le_max_left _ _,max_le (by norm_num) (Finset.sup'_le _ _ λ A _=>by linarith [(k A).2,p])⟩;have Z:zB N<=(zC (a4 m n)).card+4*m:=by{have yr:zB N<=(Vs m n).card:=by{have:=az F c i;rw[card_V_set];dsimp[N];omega};simpa[a4] using xs (m:=m) (n:=n) (by omega) (by omega) (zero_le _) yr};obtain ⟨y0,y5⟩:=z_.mpr y7;have yg:((zB N-4*m-4:ℕ):R)<=((zM G T∩zC (a4 m n)).card:R):=by{exact_mod_cast (wS G (yL m n 0 (zB N)) z4 Z (Q y5)).trans (C λ u hu=>by{rcases l.mp hu with ⟨zf,zn⟩;exact mem_inter.mpr ⟨l.mpr ⟨(l.mp zf).1,y0,y5,zn⟩,zf⟩})};have z1:∀ D,f D*((K D).card:R)<=((zM G T∩K D).card:R):=λ D=>by{by_cases h0:f D=0;{rw[h0,zero_mul];exact cN _};let x6:=(univ:Finset zA).filter (λ A=>a8 A D=true);have zq:x6.Nonempty:=⟨f3,l.mpr ⟨O _,aM D⟩⟩;obtain ⟨g,y2,zt⟩:=Finset.exists_mem_eq_sup' zq (λ A=>b A-e);have yl:f D=b g-e:=by{have z6:f D=max 0 (x6.sup' zq (λ A=>b A-e)):=rfl;rw[z6,zt] at h0 ⊢;rcases max_choice 0 (b g-e) with zk | zk <;>[exact absurd zk h0;exact zk]};have xe:(b g-e)*((K D).card:R)<=((zM G (t g)∩K D).card:R):=by{have:=zs D g (l.mp y2).2 (t g) zW;have M:(0:R)<(K D).card:=by{have:=(K0 D).2.2.1;linarith only[this,W]};rwa[← lD M]};rw[yl];exact xe.trans (nR (C λ u hu=>by{rcases mem_inter.mp hu with ⟨xc,xd⟩;rcases l.mp xc with ⟨yb,y,U,zn⟩;exact mem_inter.mpr ⟨l.mpr ⟨yb,y,(mem_inter.mp U).1,zn⟩,xd⟩}))};have yt:((zB N-4*m-4:ℕ):R)+∑ D:zA,f D*((K D).card:R)<=((zM G T).card:R):=by{let r:Option zA->Finset (Pm m n):=λ x1=>match x1 with | none=>zM G T∩zC (a4 m n) | some D=>zM G T∩K D;have ym:Pairwise (Function.onFun Disjoint r):=λ y4 y3 S=>by{rcases y4 with _ | y9 <;> rcases y3 with _ | y8 <;>[exact absurd rfl S;exact (xN (by omega) (by omega) (ap m n H y8)).mono zW zW;exact (xN (by omega) (by omega) (ap m n H y9).symm).mono zW zW;exact (xN (by omega) (by omega) (aO (λ h=>S (congrArg some h)))).mono zW zW]};have zd:∑ o:Option zA,(r o).card<=(zM G T).card:=by{rw[← yF (λ _ _ _ _ S=>ym S)];exact C (λ u hu=>by{rcases ab.mp hu with ⟨o,_,xb⟩;rcases o with _ | D <;> exact (mem_inter.mp xb).1})};have xf:((r none).card:R)+∑ D:zA,((r (some D)).card:R)<=((zM G T).card:R):=by{have xg:(∑ o:Option zA,((r o).card:R))=((r none).card:R)+∑ D:zA,((r (some D)).card:R):=by{rw[Fintype.sum_option]};rw[← xg];exact_mod_cast zd};have yd:=sL (λ (D:zA) (_:D∈(univ:Finset zA))=>z1 D);linarith};have zl:∑ D:zA,f D*(∑ A:zA,a5 N A D)-8*(48+4*(m:R))<=∑ D:zA,f D*((K D).card:R):=
  (by{rw[zU,am,yX,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul];norm_num}:∑ D:zA,f D*(∑ A:zA,a5 N A D)-8*(48+4*(m:R))=∑ D:zA,(f D*(∑ A:zA,a5 N A D)-(48+4*(m:R)))).trans_le (sL λ D _=>by{have xg:((E N H D).card:R)<=((K D).card:R)+4*(m:R):=by{exact_mod_cast (K0 D).2.1};have B:=(yB.mp (aY c i F D)).1;have:=z2 D;nlinarith})
 have y6:(T.card:R)-e*((N:R)/2)-8*48<=∑ D:zA,f D*(∑ A:zA,a5 N A D):=by{have yc:∑ D:zA,f D*(∑ A:zA,a5 N A D)=∑ A:zA,∑ D:zA,f D*a5 N A D:=by{simp_rw [zF];exact yE};have yf:∑ A:zA,(b A-e)*(∑ D:zA,a5 N A D)<=∑ A:zA,∑ D:zA,f D*a5 N A D:=sL λ A _=>by{rw[zF];exact sL λ D _=>by{have zr:=bX F A D;by_cases x4:a5 N A D=0 <;>[simp[x4];exact V ((Finset.le_sup' (λ A=>b A-e) (l.mpr ⟨O A,b8 (lt_of_le_of_ne zr (Ne.symm x4))⟩)).trans (le_max_right 0 _)) zr]}};have yh:∀ A,((t A).card:R)-e*((J A).card:R)-48<=(b A-e)*(∑ D:zA,a5 N A D):=λ A=>by{have z7:(0:R)<(J A).card:=nP (au s j F A);have x0:(b A-e)*((J A).card:R)=((t A).card:R)-e*((J A).card:R):=by{dsimp[b];field_simp};have ze:|b A-e|<=1:=yB.mpr ⟨by linarith [(k A).1,y1],by linarith [(k A).2,p]⟩;have yx:=((by ring:(b A-e)*((J A).card:R)-(b A-e)*(∑ D:zA,a5 N A D)=(b A-e)*(((J A).card:R)-∑ D:zA,a5 N A D)).trans_le (le_abs_self _)).trans_eq (abs_mul _ _) |>.trans ((mM ze (aX s j F A) (abs_nonneg _) (by norm_num)).trans_eq (one_mul 48));linarith};have ye:∑ A:zA,((J A).card:R)<=(N:R)/2:=by{rw[← Nat.cast_sum];exact (nR (by{rw[← yF (λ _ _ _ _ S=>bb S),aR F s,cS (λ y Y=>(l.mp (s Y)).1),card_oddLabels,j];omega}:∑ A:zA,(J A).card<=N/2)).trans ((lD (by norm_num:(0:R)<2)).mpr (by have:=nR (div_mul_le_self N 2);push_cast at this;exact this))};have z3:(T.card:R)-e*((N:R)/2)-8*48<=(T.card:R)-e*(∑ A:zA,((J A).card:R))-8*48:=by{have:=z ye p;linarith};exact ((z3.trans_eq (by rw[z0];push_cast;rw[zU,zU,← zF,am,yX,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul];ring)).trans (sL λ A _=>yh A)).trans (yc.symm ▸ yf)};have x2:((zB N-4*m-4:ℕ):R)=(zB N:R)-4*(m:R)-4:=by{have:4*m+4<=zB N:=by{dsimp[N];omega};rw[cast_sub (by omega),cast_sub (by omega)];push_cast;ring};have ys:e*((N:R)/2)=(zB N:R)/2:=by{dsimp[e,N] at *;have:=W.ne';field_simp};have xj:(80*(m:R)+4000:R)<=(zB N:R):=by{exact_mod_cast z8};exact_mod_cast (by linarith:(T.card:R)<=((zM G T).card:R))⟩
lemma b9 {m n:ℕ} (hm:3<=m) (zj:m<=n) (F:10^25<=m*n) (G:Vs m n ≃ eL (m*n)) {w H:FN} (s:w⊆zJ (m*n)) (j:w.card=zB (m*n)) (c:H⊆zE (m*n)) (i:H.card=zB (m*n)) (z4:∀ v∈a4 m n,zL G v∈zE (m*n)) (zs:∀ D A:zA,a8 A D=true->∀ x5⊆I (m*n) w A,((zM G x5∩zC (L m n H D)).card:R)/((zC (L m n H D)).card:R)>=(x5.card:R)/((I (m*n) w A).card:R)-(zB (m*n):R)/((m*n:ℕ):R)) : ∀ T⊆oL (m*n),T.card<=(zM G T).card := @b9_box.down m n hm zj F G w H s j c i z4 zs
theorem tier2_main:∀ m n:N,3<=m->m<=n->10^25<=m*n->∃ f:Fin m × Fin n ≃ Fin (m*n),∀ p q,OMA.S_grid_prime_labeling.gridAdj m n p q->Nat.Coprime ((f p:N)+1) ((f q:N)+1):=by
 change ∀ m n:ℕ,3<=m->m<=n->10^25<=m*n->∃ f:Pm m n ≃ Fin (m*n),∀ p q,gridAdj m n p q->Co ((f p:ℕ)+1) ((f q:ℕ)+1);intro m n hm zs W;obtain ⟨K,z9,z3⟩:=exists_subset_card_eq (wM W);obtain ⟨w,r,k⟩:=exists_subset_card_eq (wL W);let I:=L m n w;let ED:=E (m*n) w;have z1:(a4 m n).card=zB (m*n):=by{dsimp[a4];rw[yY (zero_le _) (by rw[card_V_set];have:=az W r k;omega),Nat.sub_zero]};let t:a4 m n ≃ w:=Fintype.equivOfCardEq (by simp only[fK];rw[z1,k]);have zf:=λ D=>bo hm zs W z9 z3 r k D;let s:=λ D=>Classical.choose (zf D);have zn:=λ D=>Classical.choose_spec (zf D);have U:∀ D {e:ℕ},e∈ED D->e∈eL (m*n)/\e∉w:=λ D e he=>a7.mp (by rw[← aS W r];exact ab.mpr ⟨D,O _,he⟩);have M:∀ v:Pm m n,v∈Vs m n->v∉a4 m n->∃ D:zA,v∈I D:=λ v P zu=>by{rw[← bV W r k] at P;rcases mU.mp P with hs | zw <;>[exact absurd hs zu;{rcases ab.mp zw with ⟨D,_,z2⟩;exact ⟨D,z2⟩}]};let f:Vs m n->eL (m*n):=λ v=>if F:v.1∈a4 m n then ⟨(t ⟨v.1,F⟩).1,(l.mp (r (t ⟨v.1,F⟩).2)).1⟩ else let D:=Classical.choose (M v.1 v.2 F);⟨(s D ⟨v.1,Classical.choose_spec (M v.1 v.2 F)⟩).1,(U D (s D ⟨v.1,Classical.choose_spec (M v.1 v.2 F)⟩).2).1⟩;have B:∀ (v:Vs m n) (P:v.1∈a4 m n),(f v).1=(t ⟨v.1,P⟩).1:=λ v P=>by{dsimp[f];rw[dif_pos P]};have o:∀ (D:zA) (v:Vs m n) (P:v.1∈I D),(f v).1=(s D ⟨v.1,P⟩).1:=λ D v P=>by{have F:v.1∉a4 m n:=λ hs=>X.mp (ap m n w D) hs P;dsimp[f];rw[dif_neg F];have zt:Classical.choose (M v.1 v.2 F)=D:=by{by_contra zv;exact X.mp (aO zv) (Classical.choose_spec (M v.1 v.2 F)) P};exact (by{rintro _ _ _ rfl _ _;rfl}:∀ {i Q:zA} {x:Pm m n} (h:i=Q) (h1:x∈I i) (h2:x∈I Q),(s i ⟨x,h1⟩).1=(s Q ⟨x,h2⟩).1) zt (Classical.choose_spec (M v.1 v.2 F)) P};have z8:∀ v:Vs m n,(v.1∈a4 m n/\(f v).1∈w)\/(∃ D:zA,v.1∈I D/\(f v).1∈ED D):=λ v=>by{by_cases F:v.1∈a4 m n <;>[exact Or.inl ⟨F,(B v F).symm ▸ (t ⟨v.1,F⟩).2⟩;{obtain ⟨D,c⟩:=M v.1 v.2 F;exact Or.inr ⟨D,c,(o D v c).symm ▸ (s D ⟨v.1,c⟩).2⟩}]};have zq:Function.Injective f:=λ z7 Z zx=>by{have g:(f z7).1=(f Z).1:=congrArg Subtype.val zx;rcases z8 z7 with ⟨y0,zk⟩ | ⟨i,y1,zk⟩ <;> rcases z8 Z with ⟨zy,zc⟩ | ⟨Q,zz,zc⟩ <;>[{rw[B z7 y0,B Z zy] at g;exact zO (congrArg (Subtype.val:a4 m n->Pm m n) (t.injective (zO g)))};exact absurd (g ▸ zk) (U Q zc).2;exact absurd (g.symm ▸ zc) (U i zk).2;{by_cases hD:i=Q <;>[{subst hD;rw[o i z7 y1,o i Z zz] at g;exact zO (congrArg (Subtype.val:I i->Pm m n) ((s i).injective (zO g)))};exact absurd (g.symm ▸ zc) (λ h=>X.mp (bc hD) zk h)]}]};let σ:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨zq,by simp only[fK,card_V_set,card_evenLabels]⟩);have z5:∀ v∈a4 m n,zL σ v∈zE (m*n):=λ v P=>by{have Y:=yL _ _ _ _ P;rw[(by{dsimp[zL,σ];rw[dif_pos Y];exact B ⟨v,Y⟩ P}:zL σ v=(t ⟨v,P⟩).1)];exact r (t ⟨v,P⟩).2};have hH:∀ (D:zA) {v:Pm m n} (c:v∈I D) (Y:v∈Vs m n),H (s D) v=zL σ v:=λ D {v} c Y=>by{dsimp[H,zL,σ];rw[dif_pos c,dif_pos Y];exact (o D ⟨v,Y⟩ c).symm};have ze:∀ D:zA,∀ G:FN,zM σ G∩zC (I D)=ac (s D) G:=λ D G=>by{ext u;simp only[mem_inter,zM,ac,zC,l];refine ⟨λ ⟨⟨zl,y,zp,zg⟩,⟨_,b⟩⟩=>⟨⟨zl,b⟩,y,zp,λ v P=>?_⟩,λ ⟨⟨zl,b⟩,y,zp,zg⟩=>⟨⟨zl,y,zp,λ v P=>?_⟩,⟨zl,b⟩⟩⟩ <;>[{have c:=b P;rw[hH D c (yL _ _ _ _ c)];exact zg v P};{have c:=b P;rw[← hH D c (yL _ _ _ _ c)];exact zg v P}]};refine grid_labeling_of_hall m n σ λ T=>?_;have hc:=b9 hm zs W σ z9 z3 r k z5 (λ D A J G S=>by{rw[ze D G];exact zn D A J G S}) (T.image Subtype.val) (Finset.image_subset_iff.mpr λ y _=>y.2);rwa[card_image_of_injective T Subtype.val_injective,wQ σ T] at hc
end
end GridPrimeT2

theorem OMA.solution : OMA.R_grid_prime_labeling_R2.H1 := by
 intro n _
 by_cases hs:n<6250
 · exact GridPrimeT4.small n hs
 by_cases hhi:4*n ≤ 19342813113834066795298816
 · exact Tier3.tier3_main (by omega) (by omega) (by omega) hhi
 · have hn : 4 ≤ n := by omega
   have hb : 10^25 ≤ 4*n := Nat.le_trans (by norm_num) (by omega : 19342813113834066795298816 ≤ 4*n)
   exact GridPrimeT2.tier2_main 4 n (by decide : (3:ℕ) ≤ 4) hn hb
