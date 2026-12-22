import OMAStatements.S_mo_430721

namespace OMA.S_mo_430721.Pf
open OMA.S_mo_430721
theorem sx {P : (Nat → Rat) → Prop} {x y : {x // P x}} (h : ∀ k,x.1 k = y.1 k) : x = y:=Subtype.ext (funext h)
theorem Au (a b : Rat) : ∀ k,ratPow (a*b) k = ratPow a k * ratPow b k
 | 0=>by simp [ratPow]
 | k+1=>by simp only [ratPow,Au a b k];grind
theorem Bn (a : Rat) (i : Nat) : ∀ j,ratPow a (i+j) = ratPow a i * ratPow a j
 | 0=>by simp [ratPow]
 | j+1=>by show ratPow a ((i+j)+1) = _;simp only [ratPow,Bn a i j];grind
theorem Ce (a : Rat) (h : a ≠ 0) : ∀ k,ratPow a k ≠ 0
 | 0=>by simp [ratPow]
 | k+1=>by have:=Ce a h k;simp only [ratPow];grind
theorem Av (a : Rat) : ∀ k,ratPow a⁻¹ k = (ratPow a k)⁻¹
 | 0=>by show (1:Rat) = (1:Rat)⁻¹;grind
 | k+1=>by
   simp only [ratPow,Av a k]
   by_cases h : a = 0
   · subst h;simp
   · have:=Ce a h k;grind
theorem Ax : ∀ k,ratPow 1 k = 1
 | 0=>rfl
 | k+1=>by simp only [ratPow,Ax k];grind
theorem Af : ∀ k,ratPow 0 (k+1) = 0:=λ _=>by simp [ratPow]
def sl (t : Nat → Rat) : Nat → Rat
 | 0=>0
 | k+1=>sl t k + t k
theorem Aa {t u : Nat → Rat} : ∀ K,(∀ k,k < K → t k = u k) → sl t K = sl u K
 | 0,_=>rfl
 | K+1,h=>by simp only [sl];rw [Aa K (λ k hk=>h k (by omega)),h K (by omega)]
theorem Ar (t u : Nat → Rat) : ∀ K,sl (λ k=>t k + u k) K = sl t K + sl u K
 | 0=>by simp only [sl];grind
 | K+1=>by simp only [sl,Ar t u K];grind
theorem Bi (c : Rat) (t : Nat → Rat) : ∀ K,sl (λ k=>c * t k) K = c * sl t K
 | 0=>by simp only [sl];grind
 | K+1=>by simp only [sl,Bi c t K];grind
theorem Ak (t : Nat → Rat) : ∀ K,(∀ k,k < K → t k = 0) → sl t K = 0
 | 0,_=>rfl
 | K+1,h=>by simp only [sl];rw [Ak t K (λ k hk=>h k (by omega)),h K (by omega)];grind
theorem As (t : Nat → Rat) (j : Nat) : ∀ K,j < K → (∀ k,k < K → k ≠ j → t k = 0) → sl t K = t j
 | 0,h,_=>absurd h (by omega)
 | K+1,h,h2=>by
   simp only [sl]
   by_cases hj : j = K
   · subst hj;rw [Ak t j (λ k hk=>h2 k (by omega) (by omega))];grind
   · rw [As t j K (by omega) (λ k hk=>h2 k (by omega)),h2 K (by omega) (by omega)];grind
theorem Ab (t : Nat → Rat) : ∀ K,sl t (K+1) = t 0 + sl (λ k=>t (k+1)) K
 | 0=>by simp only [sl];grind
 | K+1=>by rw [sl,Ab t K,sl];grind
def sq (P : (Nat → Rat) → Prop) (h0 : P (λ _=>0)) (hs : ∀ r x,P x → P (λ k=>r * x k))
   (ha : ∀ x y,P x → P y → P (λ k=>x k + y k)) : QVec where
 Carrier:={x // P x}
 zero:=⟨_,h0⟩
 add x y:=⟨_,ha _ _ x.2 y.2⟩
 neg x:=⟨_,hs (-1) _ x.2⟩
 smul r x:=⟨_,hs r _ x.2⟩
 add_assoc _ _ _:=(sx λ _=>Rat.add_assoc _ _ _)
 zero_add _:=(sx λ _=>Rat.zero_add _)
 add_zero _:=(sx λ _=>Rat.add_zero _)
 add_left_neg _:=(sx λ _=>by show -1 * _ + _ = (0:Rat);grind)
 add_comm _ _:=(sx λ _=>Rat.add_comm _ _)
 smul_zero _:=(sx λ _=>Rat.mul_zero _)
 zero_smul _:=(sx λ _=>Rat.zero_mul _)
 one_smul _:=(sx λ _=>Rat.one_mul _)
 mul_smul _ _ _:=(sx λ _=>Rat.mul_assoc _ _ _)
 smul_add _ _ _:=(sx λ _=>Rat.mul_add _ _ _)
 add_smul _ _ _:=(sx λ _=>Rat.add_mul _ _ _)
def Ck {P : (Nat → Rat) → Prop} {h0 hs ha} (c : Nat → Rat) (s : Nat → Nat)
   (hp : ∀ x,P x → P (λ k=>c k * x (s k))) : QLinMap (sq P h0 hs ha) (sq P h0 hs ha) where
 fn x:=⟨_,hp _ x.2⟩
 map_zero:=(sx λ _=>Rat.mul_zero _)
 map_add _ _:=(sx λ _=>Rat.mul_add _ _ _)
 map_smul _ _:=(sx λ _=>by show _ * (_ * _) = _ * (_ * _);grind)
section M
variable (n : Nat)
def cE (k : Nat) : Rat:=((k:Rat)+1) * ((n:Rat) - k)
def cH (k : Nat) : Rat:=(n:Rat) - 2*k
def cF (k : Nat) : Rat:=if k = 0 then 0 else 1
def cG (k : Nat) : Rat:=if k = 0 then 0 else if k ≤ n then 1 else 0
def PV (x : Nat → Rat) : Prop:=∃ N,∀ k,N ≤ k → x k = 0
def PL (x : Nat → Rat) : Prop:=∀ k,n < k → x k = 0
abbrev VQ : QVec:=sq PV ⟨0,λ _ _=>rfl⟩
 (λ r x ⟨N,h⟩=>⟨N,λ k hk=>by have:=h k hk;grind⟩)
 (λ x y ⟨N,h⟩ ⟨M,h'⟩=>⟨N+M,λ k hk=>by have:=h k (by omega);have:=h' k (by omega);grind⟩)
abbrev LQ : QVec:=sq (PL n) (λ _ _=>rfl)
 (λ r x h k hk=>by have:=h k hk;grind)
 (λ x y h h' k hk=>by have:=h k hk;have:=h' k hk;grind)
abbrev VM : Sl2Mod where
 V:=VQ
 actE:=Ck (cE n) (· + 1) (λ x ⟨N,h⟩=>⟨N,λ k hk=>by have:=h (k+1) (by omega);grind⟩)
 actH:=Ck (cH n) id (λ x ⟨N,h⟩=>⟨N,λ k hk=>by have:=h k (by omega);grind⟩)
 actF:=Ck cF (· - 1) (λ x ⟨N,h⟩=>⟨N+1,λ k hk=>by have:=h (k-1) (by omega);grind⟩)
 bracket_HE _:=(sx λ k=>by dsimp only [VQ,sq,Ck,cE,cH,id];grind)
 bracket_HF _:=(sx λ k=>by
   dsimp only [VQ,sq,Ck,cF,cH,id];cases k <;> simp only [Nat.add_sub_cancel] <;> grind)
 bracket_EF _:=(sx λ k=>by
   dsimp only [VQ,sq,Ck,cF,cE,cH];cases k <;> simp only [Nat.add_sub_cancel] <;> grind)
abbrev LM : Sl2Mod where
 V:=LQ n
 actE:=Ck (cE n) (· + 1) (λ x h k hk=>by have:=h (k+1) (by omega);grind)
 actH:=Ck (cH n) id (λ x h k hk=>by have:=h k hk;grind)
 actF:=Ck (cG n) (· - 1) (λ x h k hk=>by simp only [cG];grind)
 bracket_HE _:=(sx λ k=>by dsimp only [LQ,sq,Ck,cE,cH,id];grind)
 bracket_HF _:=(sx λ k=>by
   dsimp only [LQ,sq,Ck,cG,cH,id];cases k <;> simp only [Nat.add_sub_cancel] <;> grind)
 bracket_EF x:=(sx λ k=>by
   have h:=x.2 k
   dsimp only [LQ,sq,Ck,cG,cE,cH,id] at h ⊢
   cases k with
   | zero =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn;grind
    · grind
   | succ j =>
     simp only [Nat.add_sub_cancel] at h ⊢
     rcases Nat.lt_or_ge (j+1) n with h1 | h1
     · grind
     · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
       · subst h2;grind
       · grind)
end M
section W
variable (W : QVec)
def ws (g : Nat → W.Carrier) : Nat → W.Carrier
 | 0=>W.zero
 | K+1=>W.add (ws g K) (g K)
variable {W}
theorem Dp {A B C : W.Carrier} (h : W.add A (W.neg B) = C) : A = W.add C B:=by
 rw [← h,W.add_assoc,W.add_left_neg,W.add_zero]
theorem Dx (a b c d : W.Carrier) : W.add (W.add a b) (W.add c d) = W.add (W.add a c) (W.add b d):=by
 rw [W.add_assoc,W.add_assoc,← W.add_assoc b,W.add_comm b c,W.add_assoc c]
theorem Di (r s : Rat) (v : W.Carrier) : W.add (W.smul r v) (W.smul s v) = W.smul (r+s) v :=
 (W.add_smul r s v).symm
theorem Ad {g h : Nat → W.Carrier} : ∀ K,(∀ k,k < K → g k = h k) → ws W g K = ws W h K
 | 0,_=>rfl
 | K+1,e=>by simp only [ws];rw [Ad K (λ k hk=>e k (by omega)),e K (by omega)]
theorem Cj {g : Nat → W.Carrier} : ∀ K,(∀ k,k < K → g k = W.zero) → ws W g K = W.zero
 | 0,_=>rfl
 | K+1,e=>by simp only [ws];rw [Cj K (λ k hk=>e k (by omega)),e K (by omega),W.add_zero]
theorem Aj {g : Nat → W.Carrier} (N : Nat) (e : ∀ k,N ≤ k → g k = W.zero) :
   ∀ K,N ≤ K → ws W g K = ws W g N
 | 0,h=>by rw [show N = 0 by omega]
 | K+1,h=>by
   rcases Nat.eq_or_lt_of_le h with h1 | h1
   · rw [h1]
   · simp only [ws];rw [Aj N e K (by omega),e K (by omega),W.add_zero]
theorem Aw (g h : Nat → W.Carrier) : ∀ K,
   ws W (λ k=>W.add (g k) (h k)) K = W.add (ws W g K) (ws W h K)
 | 0=>(W.add_zero _).symm
 | K+1=>by simp only [ws];rw [Aw g h K,Dx]
theorem Bz (r : Rat) (g : Nat → W.Carrier) : ∀ K,ws W (λ k=>W.smul r (g k)) K = W.smul r (ws W g K)
 | 0=>(W.smul_zero r).symm
 | K+1=>by simp only [ws];rw [Bz r g K,W.smul_add]
theorem Bh {W' : QVec} (T : QLinMap W W') (g : Nat → W.Carrier) : ∀ K,
   T.fn (ws W g K) = ws W' (λ k=>T.fn (g k)) K
 | 0=>T.map_zero
 | K+1=>by simp only [ws];rw [T.map_add,Bh T g K]
theorem Ch (g : Nat → W.Carrier) : ∀ K,ws W g (K+1) = W.add (g 0) (ws W (λ k=>g (k+1)) K)
 | 0=>by simp only [ws];rw [W.zero_add,W.add_zero]
 | K+1=>by rw [ws,Ch g K,ws,W.add_assoc]
end W
theorem Ac {V W : QVec} {f g : QLinMap V W} (h : ∀ x,f.fn x = g.fn x) : f = g:=by
 cases f;cases g;congr;funext x;exact h x
theorem Am {M N : Sl2Mod} {f g : Sl2Hom M N} (h : ∀ x,f.toLin.fn x = g.toLin.fn x) : f = g:=by
 cases f;cases g;congr;exact Ac h
section U
variable {n : Nat} (M : Sl2Mod)
def fp (w : M.V.Carrier) : Nat → M.V.Carrier
 | 0=>w
 | k+1=>M.actF.fn (fp w k)
variable {M}
theorem Cw (w : BPlusHWVec M n) : ∀ k,M.actH.fn (fp M w.vec k) = M.V.smul (cH n k) (fp M w.vec k)
 | 0=>by rw [fp,w.wtH,cH];congr 1;grind
 | k+1=>by
   rw [fp,Dp (M.bracket_HF _),Cw w k,M.actF.map_smul,Di,cH,cH];congr 1;grind
theorem Cp (w : BPlusHWVec M n) : ∀ k,M.actE.fn (fp M w.vec (k+1)) = M.V.smul (cE n k) (fp M w.vec k)
 | 0=>by
   show M.actE.fn (M.actF.fn w.vec) = _
   rw [Dp (M.bracket_EF _),w.annE,M.actF.map_zero,M.V.add_zero,w.wtH,cE];congr 1;grind
 | k+1=>by
   show M.actE.fn (M.actF.fn (fp M w.vec (k+1))) = M.V.smul _ (fp M w.vec (k+1))
   rw [Dp (M.bracket_EF _),Cp w k,M.actF.map_smul,← fp,Cw w,Di,cE,cE,cH]
   congr 1;grind
end U
theorem Dk (g : Nat → VQ.Carrier) (j : Nat) : ∀ K,(ws VQ g K).1 j = sl (λ k=>(g k).1 j) K
 | 0=>rfl
 | K+1=>by rw [sl,← Dk g j K];rfl
def dl (j : Nat) : VQ.Carrier:=⟨λ k=>if k = j then 1 else 0,⟨j+1,λ k hk=>by grind⟩⟩
theorem By (x : VQ.Carrier) (N : Nat) (h : ∀ k,N ≤ k → x.1 k = 0) :
   x = ws VQ (λ k=>VQ.smul (x.1 k) (dl k)) N:=by
 apply Subtype.ext;funext j;rw [Dk]
 by_cases hj : j < N
 · rw [As _ j N hj (λ k _ hk=>by show x.1 k * (if j = k then 1 else 0) = 0;grind)]
   show _ = x.1 j * (if j = j then 1 else 0);grind
 · rw [Ak _ N (λ k hk=>by show x.1 k * (if j = k then 1 else 0) = 0;grind)];exact h j (by omega)
section U
variable {n : Nat} (M : Sl2Mod) (w : M.V.Carrier)
noncomputable def Dt (x : VQ.Carrier) : M.V.Carrier :=
 ws M.V (λ k=>M.V.smul (x.1 k) (fp M w k)) (Classical.choose x.2)
theorem Bk (x : VQ.Carrier) (N : Nat) (hN : ∀ k,N ≤ k → x.1 k = 0) :
   Dt M w x = ws M.V (λ k=>M.V.smul (x.1 k) (fp M w k)) N:=by
 have h1:=Classical.choose_spec x.2
 have e : ∀ N',(∀ k,N' ≤ k → x.1 k = 0) → ∀ k,N' ≤ k →
     M.V.smul (x.1 k) (fp M w k) = M.V.zero:=λ N' h k hk=>by rw [h k hk,M.V.zero_smul]
 unfold Dt
 rw [← Aj _ (e _ h1) (Classical.choose x.2 + N) (by omega),
   Aj _ (e _ hN) (Classical.choose x.2 + N) (by omega)]
noncomputable def Cq : QLinMap VQ M.V where
 fn:=Dt M w
 map_zero:=by rw [Bk M w _ 0 (λ _ _=>rfl)];rfl
 map_add x y:=by
   obtain ⟨N1,h1⟩:=x.2
   obtain ⟨N2,h2⟩:=y.2
   rw [Bk M w _ (N1+N2) (λ k hk=>by show x.1 k + y.1 k = 0;rw [h1 k (by omega),h2 k (by omega)];grind),
     Bk M w x (N1+N2) (λ k hk=>h1 k (by omega)),Bk M w y (N1+N2) (λ k hk=>h2 k (by omega)),← Aw]
   exact Ad _ (λ k _=>M.V.add_smul _ _ _)
 map_smul r x:=by
   obtain ⟨N,h⟩:=x.2
   rw [Bk M w _ N (λ k hk=>by show r * x.1 k = 0;rw [h k hk];grind),Bk M w x N h,← Bz]
   exact Ad _ (λ k _=>M.V.mul_smul _ _ _)
variable {M}
noncomputable def Db (w : BPlusHWVec M n) : Sl2Hom (VM n) M where
 toLin:=Cq M w.vec
 commE x:=by
   obtain ⟨N,h⟩:=x.2
   show Dt M w.vec ((VM n).actE.fn x) = M.actE.fn (Dt M w.vec x)
   rw [Bk M w.vec x (N+1) (λ k hk=>h k (by omega)),
     Bk M w.vec _ N (λ k hk=>by show cE n k * x.1 (k+1) = 0;rw [h _ (by omega)];grind),
     Bh,Ch,show fp M w.vec 0 = w.vec from rfl,M.actE.map_smul,w.annE,M.V.smul_zero,M.V.zero_add]
   refine Ad _ (λ k _=>?_)
   rw [M.actE.map_smul,Cp w,← M.V.mul_smul];congr 1;show cE n k * x.1 (k+1) = x.1 (k+1) * cE n k;grind
 commH x:=by
   obtain ⟨N,h⟩:=x.2
   show Dt M w.vec ((VM n).actH.fn x) = M.actH.fn (Dt M w.vec x)
   rw [Bk M w.vec x N h,
     Bk M w.vec _ N (λ k hk=>by show cH n k * x.1 k = 0;rw [h _ hk];grind),Bh]
   refine Ad _ (λ k _=>?_)
   rw [M.actH.map_smul,Cw w,← M.V.mul_smul];congr 1;show cH n k * x.1 k = x.1 k * cH n k;grind
 commF x:=by
   obtain ⟨N,h⟩:=x.2
   show Dt M w.vec ((VM n).actF.fn x) = M.actF.fn (Dt M w.vec x)
   rw [Bk M w.vec x N h,
     Bk M w.vec _ (N+1) (λ k hk=>by show cF k * x.1 (k-1) = 0;rw [h _ (by omega)];grind),Bh,
     Ch]
   have z : M.V.smul (cF 0 * x.1 (0-1)) (fp M w.vec 0) = M.V.zero:=by
     rw [show cF 0 * x.1 (0-1) = 0 by simp [cF],M.V.zero_smul]
   refine (congrArg (λ t=>M.V.add t _) z).trans ?_
   rw [M.V.zero_add]
   refine Ad _ (λ k _=>?_)
   rw [M.actF.map_smul];congr 1;show cF (k+1) * x.1 k = x.1 k;simp [cF]
def v0 : BPlusHWVec (VM n) n where
 vec:=dl 0
 wtH:=(sx λ k=>by
   show cH n k * (if k = 0 then 1 else 0) = n * (if k = 0 then 1 else 0);cases k <;> simp [cH] <;> grind)
 annE:=(sx λ k=>by show cE n k * (if k+1 = 0 then 1 else 0) = 0;grind)
theorem Ga : ∀ k,fp (VM n) (v0 (n:=n)).vec k = dl k
 | 0=>rfl
 | k+1=>by
   show (VM n).actF.fn (fp (VM n) (v0 (n:=n)).vec k) = dl (k+1)
   rw [Ga k];apply Subtype.ext;funext j
   show cF j * (if j - 1 = k then 1 else 0) = if j = k+1 then 1 else 0
   cases j <;> simp [cF]
theorem Cz (g : Sl2Hom (VM n) M) : ∀ k,g.toLin.fn (fp (VM n) (v0 (n:=n)).vec k) = fp M (g.toLin.fn (v0 (n:=n)).vec) k
 | 0=>rfl
 | k+1=>by rw [fp,g.commF,Cz g k];rfl
theorem Cs (w : BPlusHWVec M n) : ∃ f : Sl2Hom (VM n) M,f.toLin.fn (v0 (n:=n)).vec = w.vec ∧
   ∀ g : Sl2Hom (VM n) M,g.toLin.fn (v0 (n:=n)).vec = w.vec → g = f:=by
 refine ⟨Db w,?_,λ g hg=>Am λ x=>?_⟩
 · show Dt M w.vec (dl 0) = w.vec
   rw [Bk M w.vec _ 1 (λ k hk=>by show (if k = 0 then (1:Rat) else 0) = 0;grind)]
   show M.V.add M.V.zero (M.V.smul 1 w.vec) = w.vec;rw [M.V.zero_add,M.V.one_smul]
 · obtain ⟨N,h⟩:=x.2
   show g.toLin.fn x = Dt M w.vec x
   rw [Bk M w.vec x N h,By x N h,Bh]
   refine Ad _ (λ k _=>?_)
   have e:=By x N h
   rw [g.toLin.map_smul,← Ga,Cz,hg]
   congr 2;rw [← e]
end U
theorem Dn {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0:=λ h=>(Rat.mul_eq_zero.1 h).elim ha hb
section P
variable {n : Nat}
def Ds (n : Nat) : Sl2Hom (VM n) (LM n) where
 toLin := { fn := λ x => ⟨λ k => if k ≤ n then x.1 k else 0,λ k hk => by grind⟩
            map_zero:=(sx λ k=>by show (if k ≤ n then (0:Rat) else 0) = 0;grind)
            map_add:=λ x y=>(sx λ k=>by
              show (if k ≤ n then x.1 k + y.1 k else 0) = (if k ≤ n then x.1 k else 0) + (if k ≤ n then y.1 k else 0);grind)
            map_smul:=λ r x=>(sx λ k=>by
              show (if k ≤ n then r * x.1 k else 0) = r * (if k ≤ n then x.1 k else 0);grind) }
 commE x:=(sx λ k=>by
   show (if k ≤ n then cE n k * x.1 (k+1) else 0) = cE n k * (if k+1 ≤ n then x.1 (k+1) else 0)
   by_cases h1 : k + 1 ≤ n
   · grind
   · by_cases h2 : k = n
     · subst h2;simp only [cE];grind
     · grind)
 commH x:=(sx λ k=>by
   show (if k ≤ n then cH n k * x.1 k else 0) = cH n k * (if k ≤ n then x.1 k else 0);grind)
 commF x:=(sx λ k=>by
   show (if k ≤ n then cF k * x.1 (k-1) else 0) = cG n k * (if k - 1 ≤ n then x.1 (k-1) else 0)
   simp only [cF,cG];grind)
def pf (j j0 : Nat) : Nat → Rat
 | 0=>1
 | m+1=>pf j j0 m * (if m = j0 then 1 else cH n j - cH n m)
def pr (j0 : Nat) (x : VQ.Carrier) : Nat → VQ.Carrier
 | 0=>x
 | m+1=>if m = j0 then pr j0 x m else
     VQ.add ((VM n).actH.fn (pr j0 x m)) (VQ.smul (-(cH n m)) (pr j0 x m))
theorem Ct (j0 : Nat) (x : VQ.Carrier) (j : Nat) : ∀ m,(pr (n:=n) j0 x m).1 j = pf (n:=n) j j0 m * x.1 j
 | 0=>by simp [pr,pf]
 | m+1=>by
   simp only [pr,pf]
   by_cases h : m = j0
   · subst h;simp only [if_true];rw [Ct m x j m];grind
   · simp only [h,if_false]
     show cH n j * (pr j0 x m).1 j + -(cH n m) * (pr j0 x m).1 j = _
     rw [Ct j0 x j m];grind
theorem Df (S : Sl2Submod (VM n)) (j0 : Nat) (x : VQ.Carrier) (hx : S.P x) : ∀ m,S.P (pr (n:=n) j0 x m)
 | 0=>hx
 | m+1=>by
   simp only [pr];split
   · exact Df S j0 x hx m
   · exact S.add_mem _ _ (S.actH_mem _ (Df S j0 x hx m)) (S.smul_mem _ _ (Df S j0 x hx m))
theorem Cn (j j0 : Nat) (hj : j ≠ j0) : ∀ m,j < m → pf (n:=n) j j0 m = 0
 | 0,h=>absurd h (by omega)
 | m+1,h=>by
   simp only [pf]
   by_cases e : j = m
   · subst e;simp only [hj,if_false];grind
   · rw [Cn j j0 hj m (by omega)];grind
theorem Bx (j0 : Nat) : ∀ m,pf (n:=n) j0 j0 m ≠ 0
 | 0=>by simp [pf]
 | m+1=>by
   simp only [pf]
   have:=Bx j0 m
   by_cases e : m = j0
   · subst e;simp only [if_true];grind
   · have : (m:Rat) ≠ j0:=λ h=>e (Rat.natCast_inj.1 h)
     simp only [e,if_false,cH];grind
def er (y : VQ.Carrier) : Nat → VQ.Carrier
 | 0=>y
 | m+1=>(VM n).actE.fn (er y m)
def ep (j : Nat) : Nat → Rat
 | 0=>1
 | m+1=>cE n j * ep (j+1) m
theorem Cy (y : VQ.Carrier) : ∀ m j,(er (n:=n) y m).1 j = ep (n:=n) j m * y.1 (j+m)
 | 0,j=>by simp [er,ep]
 | m+1,j=>by
   show cE n j * (er y m).1 (j+1) = _
   rw [Cy y m (j+1),ep,show j + 1 + m = j + (m+1) by omega];grind
theorem Bw : ∀ m j,j + m ≤ n → ep (n:=n) j m ≠ 0
 | 0,j,_=>by simp [ep]
 | m+1,j,h=>by
   have:=Bw m (j+1) (by omega)
   have : (j:Rat) < n:=Rat.natCast_lt_natCast.2 (by omega)
   simp only [ep,cE]
   exact Dn (Dn (by have:=@Rat.natCast_nonneg j;grind) (by grind)) (by assumption)
theorem Ci (S : Sl2Submod (VM n)) (y : VQ.Carrier) (hy : S.P y) : ∀ m,S.P (er (n:=n) y m)
 | 0=>hy
 | m+1=>S.actE_mem _ (Ci S y hy m)
theorem Dw (S : Sl2Submod (VM n)) (x : VQ.Carrier) (hx : S.P x) (j0 : Nat) (hj : j0 ≤ n)
   (h0 : x.1 j0 ≠ 0) : ∀ y,S.P y:=by
 obtain ⟨N,hN⟩:=x.2
 have hjN : j0 < N:=by
   false_or_by_contra
   exact h0 (hN j0 (by omega))
 let y:=er (n:=n) (pr (n:=n) j0 x N) j0
 have hy : S.P y:=Ci S _ (Df S j0 x hx N) j0
 let c:=ep (n:=n) 0 j0 * (pf (n:=n) j0 j0 N * x.1 j0)
 have hc : c ≠ 0:=by
   exact Dn (Bw (n:=n) j0 0 (by omega)) (Dn (Bx (n:=n) j0 N) h0)
 have hz : VQ.smul c⁻¹ y = dl 0:=by
   apply Subtype.ext;funext j
   show c⁻¹ * (er (pr j0 x N) j0).1 j = if j = 0 then 1 else 0
   rw [Cy,Ct]
   by_cases e : j = 0
   · subst e;simp only [Nat.zero_add,if_true];grind
   · by_cases e2 : j + j0 < N
     · rw [Cn (j + j0) j0 (by omega) N e2];grind
     · rw [hN _ (by omega)];grind
 have h1 : S.P (dl 0):=hz ▸ S.smul_mem _ _ hy
 have h2 : ∀ k,S.P (dl k):=λ k=>by
   rw [← Ga (n:=n) k]
   induction k with
   | zero=>exact h1
   | succ k ih=>exact S.actF_mem _ ih
 intro z
 obtain ⟨M,hM⟩:=z.2
 rw [By z M hM]
 have : ∀ K,S.P (ws VQ (λ k=>VQ.smul (z.1 k) (dl k)) K):=λ K=>by
   induction K with
   | zero=>exact S.zero_mem
   | succ K ih=>exact S.add_mem _ _ ih (S.smul_mem _ _ (h2 K))
 exact this M
theorem Bu (x : VQ.Carrier) (h : (Ds n).toLin.fn x ≠ (LM n).V.zero) : ∃ j,j ≤ n ∧ x.1 j ≠ 0:=by
 false_or_by_contra
 apply h;apply Subtype.ext;funext k
 show (if k ≤ n then x.1 k else 0) = 0
 grind
end P
section Q
variable {n : Nat}
def Cm (y : (LQ n).Carrier) : VQ.Carrier:=⟨y.1,⟨n+1,λ k hk=>y.2 k (by omega)⟩⟩
theorem Ae (y : (LQ n).Carrier) : (Ds n).toLin.fn (Cm y) = y :=
 (sx λ k=>by
   show (if k ≤ n then y.1 k else 0) = y.1 k
   have:=y.2 k;grind)
def Dd (S : Sl2Submod (LM n)) : Sl2Submod (VM n) where
 P x:=S.P ((Ds n).toLin.fn x)
 zero_mem:=by rw [(Ds n).toLin.map_zero];exact S.zero_mem
 add_mem x y hx hy:=by rw [(Ds n).toLin.map_add];exact S.add_mem _ _ hx hy
 smul_mem r x hx:=by rw [(Ds n).toLin.map_smul];exact S.smul_mem _ _ hx
 actE_mem x hx:=by rw [(Ds n).commE];exact S.actE_mem _ hx
 actH_mem x hx:=by rw [(Ds n).commH];exact S.actH_mem _ hx
 actF_mem x hx:=by rw [(Ds n).commF];exact S.actF_mem _ hx
theorem Cx (S : Sl2Submod (VM n)) (hS : IsProperSubmod S) (x : VQ.Carrier) (hx : S.P x) :
   (Ds n).toLin.fn x = (LM n).V.zero:=by
 false_or_by_contra
 obtain ⟨j,hj,h0⟩:=Bu x (by assumption)
 obtain ⟨y,hy⟩:=hS
 exact hy (Dw S x hx j hj h0 y)
theorem Da : IsIrreducible (LM n):=by
 refine ⟨⟨⟨λ k=>if k = 0 then 1 else 0,λ k hk=>by grind⟩,λ h=>?_⟩,λ S v hv hne x=>?_⟩
 · have:=congrArg (λ z : (LQ n).Carrier=>z.1 0) h
   exact absurd this (by show ¬ ((if 0 = 0 then (1:Rat) else 0) = 0);simp)
 · rw [← Ae v] at hne hv
   obtain ⟨j,hj,h0⟩:=Bu _ hne
   have : S.P ((Ds n).toLin.fn (Cm x)):=Dw (Dd S) (Cm v) hv j hj h0 (Cm x)
   rwa [Ae] at this
def cs (n : Nat) : Nat → Rat
 | 0=>1
 | k+1=>cs n k * cE n k
theorem Cb : ∀ k,k ≤ n → cs n k ≠ 0
 | 0,_=>by simp [cs]
 | k+1,h=>by
   have : (k:Rat) < n:=Rat.natCast_lt_natCast.2 (by omega)
   simp only [cs,cE]
   exact Dn (Cb k (by omega)) (Dn (by have:=@Rat.natCast_nonneg k;grind) (by grind))
def B (n : Nat) (x y : Nat → Rat) : Rat:=sl (λ k=>cs n k * x k * y k) (n+1)
theorem At (x y : Nat → Rat) : B n x y = B n y x :=
 Aa _ (λ k _=>by grind)
theorem Dy (x y : Nat → Rat) : B n (λ k=>cE n k * x (k+1)) y = B n x (λ k=>cF k * y (k-1)):=by
 unfold B
 rw [Ab (λ k=>cs n k * x k * (cF k * y (k-1))),sl]
 have e : cs n n * (cE n n * x (n+1)) * y n = 0:=by simp only [cE];grind
 rw [show cs n n * (cE n n * x (n+1)) * y n = 0 from e]
 have e2 : cs n 0 * x 0 * (cF 0 * y (0-1)) = 0:=by simp [cF]
 rw [e2]
 have : ∀ k,k < n → cs n k * (cE n k * x (k+1)) * y k = cs n (k+1) * x (k+1) * (cF (k+1) * y (k+1-1)) :=
   λ k _=>by simp only [cs,cF];grind
 rw [Aa n this];grind
theorem Dj (x y : Nat → Rat) : B n (λ k=>cH n k * x k) y = B n x (λ k=>cH n k * y k) :=
 Aa _ (λ k _=>by grind)
theorem Dv (x y : Nat → Rat) : B n (λ k=>cF k * x (k-1)) y = B n x (λ k=>cE n k * y (k+1)):=by
 rw [At,← Dy,At]
theorem Du (x y : Nat → Rat) : B n (λ k=>cG n k * x (k-1)) y = B n (λ k=>cF k * x (k-1)) y :=
 Aa _ (λ k hk=>by simp only [cG,cF];grind)
theorem Cv (x : Nat → Rat) (k : Nat) (hk : k ≤ n) : B n x (dl k).1 = cs n k * x k:=by
 unfold B
 rw [As _ k (n+1) (by omega) (λ j _ hj=>by show _ * (if j = k then (1:Rat) else 0) = 0;grind)]
 show _ * (if k = k then (1:Rat) else 0) = _;grind
def Do (x : Nat → Rat) : QLinMap VQ qVecRat where
 fn y:=B n x y.1
 map_zero:=Ak _ _ (λ k _=>by show _ * (0:Rat) = 0;grind)
 map_add y z:=by
   show B n x (λ k=>y.1 k + z.1 k) = B n x y.1 + B n x z.1
   unfold B;rw [← Ar];exact Aa _ (λ k _=>by grind)
 map_smul r y:=by
   show B n x (λ k=>r * y.1 k) = r * B n x y.1
   unfold B;rw [← Bi];exact Aa _ (λ k _=>by grind)
theorem Ai (x y : Nat → Rat) : Do (n:=n) (λ k=>x k + y k) = (dualQVec VQ).add (Do (n:=n) x) (Do (n:=n) y) :=
 Ac λ z=>by
   show B n _ _ = B n _ _ + B n _ _
   unfold B;rw [← Ar];exact Aa _ (λ k _=>by grind)
theorem Ba (r : Rat) (x : Nat → Rat) : Do (n:=n) (λ k=>r * x k) = (dualQVec VQ).smul r (Do (n:=n) x) :=
 Ac λ z=>by
   show B n _ _ = r * B n _ _
   unfold B;rw [← Bi];exact Aa _ (λ k _=>by grind)
def De : Sl2Hom (VM n) (tauDual (VM n)) where
 toLin := { fn := λ x => Do x.1
            map_zero:=Ac λ z=>Ak _ _ (λ k _=>by show _ * (0:Rat) * _ = 0;grind)
            map_add:=λ x y=>Ai x.1 y.1
            map_smul:=λ r x=>Ba r x.1 }
 commE x:=Ac λ y=>Dy x.1 y.1
 commH x:=Ac λ y=>Dj x.1 y.1
 commF x:=Ac λ y=>Dv x.1 y.1
def Cr : Sl2Hom (LM n) (tauDual (VM n)) where
 toLin := { fn := λ x => Do x.1
            map_zero:=Ac λ z=>Ak _ _ (λ k _=>by show _ * (0:Rat) * _ = 0;grind)
            map_add:=λ x y=>Ai x.1 y.1
            map_smul:=λ r x=>Ba r x.1 }
 commE x:=Ac λ y=>Dy x.1 y.1
 commH x:=Ac λ y=>Dj x.1 y.1
 commF x:=Ac λ y=>(Du x.1 y.1).trans (Dv x.1 y.1)
theorem Be (x : VQ.Carrier) : (De (n:=n)).toLin.fn x = (tauDual (VM n)).V.zero ↔
   (Ds n).toLin.fn x = (LM n).V.zero:=by
 constructor
 · intro h;apply Subtype.ext;funext k
   show (if k ≤ n then x.1 k else 0) = 0
   by_cases hk : k ≤ n
   · have e:=congrArg (λ f : QLinMap VQ qVecRat=>f.fn (dl k)) h
     have e2 : cs n k * x.1 k = 0:=(Cv x.1 k hk).symm.trans e
     have:=Cb k hk
     simp only [hk,if_true];exact (Rat.mul_eq_zero.1 e2).resolve_left this
   · simp [hk]
 · intro h;apply Ac;intro y
   show B n x.1 y.1 = 0
   exact Ak _ _ (λ k hk=>by
     have e : (if k ≤ n then x.1 k else 0) = 0:=congrArg (λ z : (LQ n).Carrier=>z.1 k) h
     have hx : x.1 k = 0:=by rw [if_pos (by omega)] at e;exact e
     show _ * x.1 k * _ = 0
     rw [hx,Rat.mul_zero,Rat.zero_mul])
theorem Bp (z1 z2 : (LQ n).Carrier) (h : (Cr (n:=n)).toLin.fn z1 = (Cr (n:=n)).toLin.fn z2) : z1 = z2:=by
 apply Subtype.ext;funext k
 by_cases hk : k ≤ n
 · have e:=congrArg (λ f : QLinMap VQ qVecRat=>f.fn (dl k)) h
   have e2 : cs n k * z1.1 k = cs n k * z2.1 k:=(Cv z1.1 k hk).symm.trans (e.trans (Cv z2.1 k hk))
   have:=Cb k hk
   have e3 : cs n k * (z1.1 k - z2.1 k) = 0:=by grind
   have:=(Rat.mul_eq_zero.1 e3).resolve_left this;grind
 · rw [z1.2 k (by omega),z2.2 k (by omega)]
theorem Bt (φ : (tauDual (VM n)).V.Carrier) : (∃ z,(Cr (n:=n)).toLin.fn z = φ) ↔
   (∃ x,(De (n:=n)).toLin.fn x = φ):=by
 constructor
 · rintro ⟨z,rfl⟩;exact ⟨Cm z,rfl⟩
 · rintro ⟨x,rfl⟩
   refine ⟨(Ds n).toLin.fn x,Ac λ y=>Aa _ (λ k hk=>?_)⟩
   show cs n k * (if k ≤ n then x.1 k else 0) * y.1 k = _
   simp only [show k ≤ n by omega,if_true]
theorem Cu (W : Sl2Mod) : ∃ (toHW : BMinusProj W n → BPlusHWVec (tauDual W) n)
   (ofHW : BPlusHWVec (tauDual W) n → BMinusProj W n),
   (∀ p,ofHW (toHW p) = p) ∧ (∀ w,toHW (ofHW w) = w) :=
 ⟨λ p=>⟨p.func,Ac λ v=>p.wtH v,Ac λ v=>p.annF v⟩,
  λ w=>⟨w.vec,λ v=>congrArg (λ f : QLinMap W.V qVecRat=>f.fn v) w.wtH,
    λ v=>congrArg (λ f : QLinMap W.V qVecRat=>f.fn v) w.annE⟩,
  λ _=>rfl,λ _=>rfl⟩
end Q
abbrev SP:=List (Nat × Rat)
def Dh (s : Rat) : SP → Rat
 | []=>0
 | m :: L=>m.2 * ratPow s m.1 + Dh s L
def cf (e : Nat) : SP → Rat
 | []=>0
 | m :: L=>(if m.1 = e then m.2 else 0) + cf e L
def eb : SP → Nat
 | []=>0
 | m :: L=>m.1 + 1 + eb L
theorem Cc : ∀ L : SP,∀ m ∈ L,m.1 < eb L
 | [],_,h=>absurd h (by simp)
 | p :: L,m,h=>by
   rcases List.mem_cons.1 h with h | h
   · subst h;simp only [eb];omega
   · have:=Cc L m h;simp only [eb];omega
theorem Bb : ∀ (L : SP) e,(∀ m ∈ L,m.1 < e) → cf e L = 0
 | [],_,_=>rfl
 | p :: L,e,h=>by
   simp only [cf];rw [Bb L e (λ m hm=>h m (.tail _ hm))]
   have:=h p (.head _);grind
theorem Az (s : Rat) : ∀ (L : SP) K,(∀ m ∈ L,m.1 < K) → Dh s L = sl (λ i=>cf i L * ratPow s i) K
 | [],K,_=>(Ak _ K (λ _ _=>by simp [cf])).symm
 | p :: L,K,h=>by
   simp only [Dh,cf]
   rw [Az s L K (λ m hm=>h m (.tail _ hm))]
   have e1 : sl (λ i=>((if p.1 = i then p.2 else 0) + cf i L) * ratPow s i) K =
       sl (λ i=>(if p.1 = i then p.2 else 0) * ratPow s i) K + sl (λ i=>cf i L * ratPow s i) K:=by
     rw [← Ar];exact Aa _ (λ _ _=>by grind)
   rw [e1,As (λ i=>(if p.1 = i then p.2 else 0) * ratPow s i) p.1 K (h p (.head _)) (λ k _ hk=>by rw [if_neg (λ e=>hk e.symm)];exact Rat.zero_mul _)]
   simp only [if_true]
def ev (s : Rat) : List Rat → Rat
 | []=>0
 | a :: l=>a + s * ev s l
def cl (g : Nat → Rat) : Nat → List Rat
 | 0=>[]
 | K+1=>g 0 :: cl (λ i=>g (i+1)) K
theorem Bq (s : Rat) : ∀ K (g : Nat → Rat),ev s (cl g K) = sl (λ i=>g i * ratPow s i) K
 | 0,_=>rfl
 | K+1,g=>by
   simp only [cl,ev];rw [Bq s K,Ab,← Bi];simp only [ratPow]
   congr 1
   · grind
   · exact Aa _ (λ _ _=>by grind)
theorem Aq : ∀ K (g : Nat → Rat) i,i < K → g i ∈ cl g K
 | 0,_,_,h=>absurd h (by omega)
 | K+1,g,i,h=>by
   cases i with
   | zero=>exact .head _
   | succ i=>exact .tail _ (Aq K (λ j=>g (j+1)) i (by omega))
theorem An : ∀ K (g : Nat → Rat) s,s ∈ cl g K → ∃ i,i < K ∧ s = g i
 | 0,_,_,h=>absurd h (by simp [cl])
 | K+1,g,s,h=>by
   rcases List.mem_cons.1 h with h | h
   · exact ⟨0,by omega,h⟩
   · obtain ⟨i,hi,e⟩:=An K _ s h;exact ⟨i+1,by omega,e⟩
theorem Bd : ∀ K (g : Nat → Rat),(cl g K).length = K
 | 0,_=>rfl
 | K+1,g=>by simp only [cl,List.length_cons,Bd K]
def dv (r : Rat) : List Rat → List Rat
 | []=>[]
 | _ :: l=>if l = [] then [] else ev r l :: dv r l
theorem Bo (r : Rat) : ∀ l : List Rat,(dv r l).length + 1 = l.length ∨ l = []
 | []=>Or.inr rfl
 | a :: l=>by
   simp only [dv];split
   · subst l;simp
   · rcases Bo r l with h | h
     · left;simp only [List.length_cons];omega
     · contradiction
theorem Cd (r s : Rat) : ∀ l,ev s l = ev r l + (s - r) * ev s (dv r l)
 | []=>by simp only [ev,dv];grind
 | a :: l=>by
   simp only [dv];split
   · subst l;simp only [ev];grind
   · simp only [ev];rw [Cd r s l];grind
theorem Co (r : Rat) : ∀ l,(∀ c ∈ dv r l,c = 0) → ev r l = 0 → ∀ a ∈ l,a = 0
 | [],_,_,a,h=>absurd h (by simp)
 | b :: l,h1,h2,a,h=>by
   simp only [dv] at h1
   split at h1
   · subst l;simp only [ev] at h2;simp at h;grind
   · have e1:=h1 _ (.head _)
     have e2:=Co r l (λ c hc=>h1 c (.tail _ hc)) e1
     simp only [ev] at h2
     rcases List.mem_cons.1 h with h | h
     · rw [e1] at h2;grind
     · exact e2 a h
theorem dz : ∀ (T l : List Rat),T.Pairwise (· ≠ ·) → l.length ≤ T.length → (∀ s ∈ T,ev s l = 0) → ∀ a ∈ l,a = 0
 | [],l,_,hl,_,a,h=>by
   have : l = []:=List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at hl;omega)
   subst this;simp at h
 | r :: T,l,hT,hl,hz,a,h=>by
   rcases Bo r l with e | e
   · have hp:=List.pairwise_cons.1 hT
     refine Co r l (dz T (dv r l) hp.2 (by simp only [List.length_cons] at hl;omega) (λ s hs=>?_)) (hz r (.head _)) a h
     have:=Cd r s l
     rw [hz s (.tail _ hs),hz r (.head _)] at this
     have hne : s - r ≠ 0:=λ e=>hp.1 s hs (by grind)
     have h3 : (s - r) * ev s (dv r l) = 0:=by grind
     exact (Rat.mul_eq_zero.1 h3).resolve_left hne
   · subst e;simp at h
theorem Ca : ∀ K (g : Nat → Rat),(∀ i j,g i = g j → i = j) → (cl g K).Pairwise (· ≠ ·)
 | 0,_,_=>List.Pairwise.nil
 | K+1,g,hg=>by
   simp only [cl]
   refine List.pairwise_cons.2 ⟨λ s hs e=>?_,Ca K _ (λ i j e=>by have:=hg _ _ e;omega)⟩
   obtain ⟨i,_,e2⟩:=An K _ s hs
   have:=hg _ _ (e.trans e2);omega
def Dz (K : Nat) : List Rat:=cl (λ i=>(i:Rat) + 1) K
theorem Bf (K : Nat) : (Dz K).Pairwise (· ≠ ·) :=
 Ca K _ (λ i j e=>Rat.natCast_inj.1 (by grind))
theorem DZ (g : Nat → Rat) (K : Nat) (h : ∀ s : Rat,s ≠ 0 → sl (λ i=>g i * ratPow s i) K = 0) :
   ∀ i,i < K → g i = 0:=λ i hi =>
 dz (Dz K) (cl g K) (Bf K) (by rw [Dz,Bd,Bd];omega)
   (λ s hs=>by
     obtain ⟨j,_,e⟩:=An K _ s hs
     rw [Bq];exact h s (by subst e;have:=@Rat.natCast_nonneg j;grind))
   _ (Aq K g i hi)
theorem SZ (L1 L2 : SP) (h : ∀ s : Rat,s ≠ 0 → Dh s L1 = Dh s L2) (e : Nat) : cf e L1 = cf e L2:=by
 let K:=eb L1 + eb L2 + e + 1
 have h1:=λ s=>Az s L1 K (λ m hm=>by have:=Cc L1 m hm;omega)
 have h2:=λ s=>Az s L2 K (λ m hm=>by have:=Cc L2 m hm;omega)
 have:=DZ (λ i=>cf i L1 - cf i L2) K (λ s hs=>by
   have:=h s hs;rw [h1,h2] at this
   rw [show (λ i=>(cf i L1 - cf i L2) * ratPow s i) = λ i=>cf i L1 * ratPow s i + (-1) * (cf i L2 * ratPow s i) from funext λ _=>by grind,
     Ar,Bi,this];grind) e (by omega)
 grind
theorem Dr (a b c d s : Rat) (ex : Nat×Nat×Nat×Nat×Rat → Nat) (cc : Nat×Nat×Nat×Nat×Rat → Rat)
   (h : ∀ m : Nat×Nat×Nat×Nat×Rat,m.2.2.2.2 * ratPow a m.1 * ratPow b m.2.1 * ratPow c m.2.2.1 * ratPow d m.2.2.2.1 = cc m * ratPow s (ex m)) :
   ∀ P : Poly4,evalPoly4 P a b c d = Dh s (P.map λ m=>(ex m,cc m))
 | []=>rfl
 | m :: P=>by
   show _ + evalPoly4 P a b c d = _
   rw [Dr a b c d s ex cc h P,h];rfl
def sh (L : SP) (k : Nat) : SP:=L.map λ m=>(m.1 + k,m.2)
def rf (L : SP) (R : Nat) : SP:=L.map λ m=>(R - m.1,m.2)
theorem Bj (s : Rat) (k : Nat) : ∀ L,Dh s (sh L k) = ratPow s k * Dh s L
 | []=>by simp only [sh,List.map,Dh];grind
 | m :: L=>by
   have:=Bj s k L;simp only [sh,List.map,Dh,Bn] at this ⊢;rw [this];grind
theorem Bv (e k : Nat) : ∀ L,cf (e + k) (sh L k) = cf e L
 | []=>rfl
 | m :: L=>by
   have:=Bv e k L;simp only [sh,List.map,cf] at this ⊢;rw [this]
   by_cases h : m.1 = e <;> simp [h] <;> omega
theorem Bm (e k : Nat) (h : e < k) : ∀ L,cf e (sh L k) = 0
 | []=>rfl
 | m :: L=>by
   have:=Bm e k h L;simp only [sh,List.map,cf] at this ⊢;rw [this]
   rw [if_neg (by omega)];grind
theorem Bc (s : Rat) (hs : s ≠ 0) (R : Nat) : ∀ L : SP,(∀ m ∈ L,m.1 ≤ R) →
   Dh s (rf L R) = ratPow s R * Dh s⁻¹ L
 | [],_=>by simp only [rf,List.map,Dh];grind
 | m :: L,h=>by
   have:=Bc s hs R L (λ p hp=>h p (.tail _ hp))
   simp only [rf,List.map,Dh] at this ⊢;rw [this]
   have e1:=Bn s (R - m.1) m.1
   rw [show R - m.1 + m.1 = R by have:=h m (.head _);omega] at e1
   rw [e1,Av];have:=Ce s hs m.1;grind
theorem Br (R j : Nat) (hj : j ≤ R) : ∀ L : SP,(∀ m ∈ L,m.1 ≤ R) → cf (R - j) (rf L R) = cf j L
 | [],_=>rfl
 | m :: L,h=>by
   have:=Br R j hj L (λ p hp=>h p (.tail _ hp))
   simp only [rf,List.map,cf] at this ⊢;rw [this]
   have:=h m (.head _)
   by_cases e : m.1 = j
   · rw [if_pos (by omega),if_pos e]
   · rw [if_neg (by omega),if_neg e]
theorem Bg (R e : Nat) (he : R < e) (L : SP) : cf e (rf L R) = 0 :=
 Bb _ _ (λ m hm=>by
   simp only [rf,List.mem_map] at hm;obtain ⟨p,_,rfl⟩:=hm;show R - p.1 < e;omega)
theorem Cg (t : Nat → Rat) (N : Nat) (h : ∀ k,N ≤ k → t k = 0) : ∀ K,N ≤ K → sl t K = sl t N
 | 0,hK=>by rw [show N = 0 by omega]
 | K+1,hK=>by
   rcases Nat.eq_or_lt_of_le hK with e | e
   · rw [e]
   · rw [sl,Cg t N h K (by omega),h K (by omega)];grind
theorem Dc : ∀ L : SP,Dh 0 L = cf 0 L
 | []=>rfl
 | m :: L=>by
   simp only [Dh,cf,Dc L]
   cases h : m.1 with
   | zero=>simp [ratPow]
   | succ k=>simp [Af]
theorem Cf (s : Rat) (L : SP) (h : ∀ e,cf e L = 0) : Dh s L = 0:=by
 rw [Az s L (eb L) (Cc L)];exact Ak _ _ (λ k _=>by rw [h];grind)
theorem Ag {g h : SL2} (h1 : g.a = h.a) (h2 : g.b = h.b) (h3 : g.c = h.c) (h4 : g.d = h.d) : g = h:=by
 cases g;cases h;simp only at h1 h2 h3 h4;subst h1 h2 h3 h4;rfl
theorem Dq {a : Rat} (h : a ≠ 0) : a⁻¹ ≠ 0:=λ e=>h (by grind)
section S
variable {n : Nat}
def bl (x : Nat → Rat) : Nat → Poly4
 | 0=>[]
 | K+1=>(0,K,0,n - K,x K) :: bl x K
theorem Bs (x : Nat → Rat) (a b c d : Rat) : ∀ K,
   evalPoly4 (bl (n:=n) x K) a b c d = sl (λ m=>x m * ratPow b m * ratPow d (n - m)) K
 | 0=>rfl
 | K+1=>by
   show x K * ratPow a 0 * ratPow b K * ratPow c 0 * ratPow d (n-K) + evalPoly4 (bl x K) a b c d = _
   rw [Bs x a b c d K,sl];simp only [ratPow];grind
def es (x : (LQ n).Carrier) (g : SL2) : Rat:=evalPoly4 (bl (n:=n) x.1 (n+1)) g.a g.b g.c g.d
theorem Ap (x : (LQ n).Carrier) : IsBorelWeilSectionMinus n (es x):=by
 refine ⟨⟨_,λ g=>rfl⟩,λ g t ht u=>?_⟩
 unfold es;rw [Bs,Bs,← Bi]
 apply Aa;intro m hm
 show x.1 m * ratPow (g.a * 0 + g.b * t⁻¹) m * ratPow (g.c * 0 + g.d * t⁻¹) (n - m) = _
 rw [show g.a * 0 + g.b * t⁻¹ = g.b * t⁻¹ by grind,show g.c * 0 + g.d * t⁻¹ = g.d * t⁻¹ by grind,
   Au,Au,Av,Av]
 have e3:=Bn t m (n - m);rw [show m + (n - m) = n by omega] at e3
 rw [e3];have:=Ce t ht m;have:=Ce t ht (n-m);grind
def hS (s : Rat) : SL2:=⟨1,s,0,1,by grind⟩
def wS (r : Rat) : SL2:=⟨0,1,-1,r,by grind⟩
def lS (r : Rat) : SL2:=⟨1,0,r,1,by grind⟩
def vS (q : Rat) : SL2:=⟨q,-1,1,0,by grind⟩
theorem R1 (F : SL2 → Rat) (hF : IsBorelWeilSectionMinus n F) (g : SL2) (hd : g.d ≠ 0) :
   F g = ratPow g.d n * F (hS (g.b / g.d)):=by
 have e : g = SL2.mul (hS (g.b / g.d)) (bMinus g.d⁻¹ (Dq hd) g.c):=by
   have:=g.det_eq
   exact Ag (by show _ = 1 * g.d⁻¹ + g.b / g.d * g.c;grind) (by show _ = 1 * 0 + g.b / g.d * g.d⁻¹⁻¹;grind)
     (by show _ = 0 * g.d⁻¹ + 1 * g.c;grind) (by show _ = 0 * 0 + 1 * g.d⁻¹⁻¹;grind)
 rw [show F g = _ from congrArg F e,hF.2,Av];have:=Ce _ hd n;grind
theorem R2 (F : SL2 → Rat) (hF : IsBorelWeilSectionMinus n F) (g : SL2) (hb : g.b ≠ 0) :
   F g = ratPow g.b n * F (wS (g.d / g.b)):=by
 have e : g = SL2.mul (wS (g.d / g.b)) (bMinus g.b⁻¹ (Dq hb) g.a):=by
   have:=g.det_eq
   exact Ag (by show _ = 0 * g.b⁻¹ + 1 * g.a;grind) (by show _ = 0 * 0 + 1 * g.b⁻¹⁻¹;grind)
     (by show _ = -1 * g.b⁻¹ + g.d / g.b * g.a;grind) (by show _ = -1 * 0 + g.d / g.b * g.b⁻¹⁻¹;grind)
 rw [show F g = _ from congrArg F e,hF.2,Av];have:=Ce _ hb n;grind
theorem R3 (F : SL2 → Rat) (hF : IsBorelWeilSectionPlus n F) (g : SL2) (ha : g.a ≠ 0) :
   F g = (ratPow g.a n)⁻¹ * F (lS (g.c / g.a)):=by
 have e : g = SL2.mul (lS (g.c / g.a)) (bPlus g.a ha g.b):=by
   have:=g.det_eq
   exact Ag (by show _ = 1 * g.a + 0 * 0;grind) (by show _ = 1 * g.b + 0 * g.a⁻¹;grind)
     (by show _ = g.c / g.a * g.a + 1 * 0;grind) (by show _ = g.c / g.a * g.b + 1 * g.a⁻¹;grind)
 rw [show F g = _ from congrArg F e,hF.2]
theorem R4 (F : SL2 → Rat) (hF : IsBorelWeilSectionPlus n F) (g : SL2) (hc : g.c ≠ 0) :
   F g = (ratPow g.c n)⁻¹ * F (vS (g.a / g.c)):=by
 have e : g = SL2.mul (vS (g.a / g.c)) (bPlus g.c hc g.d):=by
   have:=g.det_eq
   exact Ag (by show _ = g.a / g.c * g.c + -1 * 0;grind) (by show _ = g.a / g.c * g.d + -1 * g.c⁻¹;grind)
     (by show _ = 1 * g.c + 0 * 0;grind) (by show _ = 1 * g.d + 0 * g.c⁻¹;grind)
 rw [show F g = _ from congrArg F e,hF.2]
end S
section T
variable {n : Nat}
theorem Ao (F : SL2 → Rat) (hF : IsBorelWeilSectionMinus n F) : ∃ x : (LQ n).Carrier,es x = F:=by
 obtain ⟨P,hP⟩:=hF.1
 let Lφ : SP:=P.map λ m=>(m.2.1,m.2.2.2.2 * ratPow 1 m.1 * ratPow 0 m.2.2.1 * ratPow 1 m.2.2.2.1)
 let Lψ : SP:=P.map λ m=>(m.2.2.2.1,m.2.2.2.2 * ratPow 0 m.1 * ratPow 1 m.2.1 * ratPow (-1) m.2.2.1)
 have hφ : ∀ s,F (hS s) = Dh s Lφ:=λ s=>by rw [hP];exact Dr 1 s 0 1 s _ _ (λ m=>by grind) P
 have hψ : ∀ r,F (wS r) = Dh r Lψ:=λ r=>by rw [hP];exact Dr 0 1 (-1) r r _ _ (λ m=>by grind) P
 let E:=eb Lψ
 have hE : ∀ m ∈ Lψ,m.1 ≤ E + n:=λ m hm=>by have:=Cc Lψ m hm;omega
 have key : ∀ s : Rat,s ≠ 0 → Dh s (sh Lφ E) = Dh s (rf Lψ (E + n)):=λ s hs=>by
   rw [Bj,Bc s hs _ _ hE,← hφ,← hψ,R2 F hF (hS s) hs,Bn,
     show (hS s).d / (hS s).b = s⁻¹ by show 1 / s = s⁻¹;grind,show (hS s).b = s from rfl];grind
 have hc:=SZ _ _ key
 have hbig : ∀ m,n < m → cf m Lφ = 0:=λ m hm=>by
   rw [← Bv m E,hc,Bg _ _ (by omega)]
 have htop : cf n Lφ = cf 0 Lψ:=by
   rw [← Bv n E,hc,← Br (E+n) 0 (by omega) Lψ hE];congr 1;omega
 refine ⟨⟨λ m=>if m ≤ n then cf m Lφ else 0,λ k hk=>by show (if k ≤ n then cf k Lφ else 0) = 0;rw [if_neg (by omega)]⟩,funext λ g=>?_⟩
 unfold es;rw [Bs]
 by_cases hd : g.d = 0
 · have hb : g.b ≠ 0:=λ e=>by have:=g.det_eq;rw [hd,e] at this;grind
   rw [R2 F hF g hb,hψ,hd,show (0:Rat) / g.b = 0 by grind,Dc,← htop,
     As _ n (n+1) (by omega) (λ k hk e=>by
       show (if k ≤ n then cf k Lφ else 0) * _ * ratPow 0 (n-k) = 0
       rw [show n - k = (n - k - 1) + 1 by omega,Af];grind)]
   show (if n ≤ n then cf n Lφ else 0) * _ * ratPow 0 (n-n) = _
   simp only [Nat.le_refl,if_true,Nat.sub_self,ratPow];grind
 · rw [R1 F hF g hd,hφ,Az _ _ (eb Lφ + n + 1) (λ m hm=>by have:=Cc Lφ m hm;omega),
     Cg (λ k=>cf k Lφ * ratPow (g.b / g.d) k) (n+1) (λ k hk=>by rw [hbig k (by omega)];grind) _ (by omega),← Bi]
   apply Aa;intro m hm
   show (if m ≤ n then cf m Lφ else 0) * _ * _ = _
   rw [if_pos (by omega),show g.b / g.d = g.b * g.d⁻¹ by grind,Au,Av]
   have e3:=Bn g.d m (n - m);rw [show m + (n - m) = n by omega] at e3
   rw [e3];have:=Ce _ hd m;grind
theorem Ay (x y : (LQ n).Carrier) (h : es x = es y) : x = y:=by
 have:=DZ (λ m=>x.1 m - y.1 m) (n+1) (λ s _=>by
   have e:=congrArg (λ f=>f (hS s)) h
   simp only [es,Bs,show (hS s).b = s from rfl,show (hS s).d = 1 from rfl,Ax] at e
   have e2 : sl (λ i=>(x.1 i - y.1 i) * ratPow s i) (n+1) = sl (λ i=>x.1 i * ratPow s i * 1) (n+1) +
       (-1) * sl (λ i=>y.1 i * ratPow s i * 1) (n+1):=by
     rw [← Bi,← Ar];exact Aa _ (λ _ _=>by grind)
   rw [e2,e];grind)
 apply Subtype.ext;funext m
 by_cases hm : m ≤ n
 · have:=this m (by omega);grind
 · rw [x.2 m (by omega),y.2 m (by omega)]
theorem Dg (F : SL2 → Rat) (hF : IsBorelWeilSectionPlus n F) (hn : 1 ≤ n) (g : SL2) : F g = 0:=by
 obtain ⟨P,hP⟩:=hF.1
 let Lχ : SP:=P.map λ m=>(m.2.2.1,m.2.2.2.2 * ratPow 1 m.1 * ratPow 0 m.2.1 * ratPow 1 m.2.2.2.1)
 let Lω : SP:=P.map λ m=>(m.1,m.2.2.2.2 * ratPow (-1) m.2.1 * ratPow 1 m.2.2.1 * ratPow 0 m.2.2.2.1)
 have hχ : ∀ r,F (lS r) = Dh r Lχ:=λ r=>by rw [hP];exact Dr 1 0 r 1 r _ _ (λ m=>by grind) P
 have hω : ∀ q,F (vS q) = Dh q Lω:=λ q=>by rw [hP];exact Dr q (-1) 1 0 q _ _ (λ m=>by grind) P
 let E:=eb Lω
 have hE : ∀ m ∈ Lω,m.1 ≤ E:=λ m hm=>by have:=Cc Lω m hm;omega
 have key : ∀ r : Rat,r ≠ 0 → Dh r (sh Lχ (E + n)) = Dh r (rf Lω E):=λ r hr=>by
   rw [Bj,Bc r hr _ _ hE,← hχ,← hω,R4 F hF (lS r) hr,Bn,
     show (lS r).a / (lS r).c = r⁻¹ by show 1 / r = r⁻¹;grind,show (lS r).c = r from rfl]
   have:=Ce r hr n;grind
 have hc:=SZ _ _ key
 have z1 : ∀ m,cf m Lχ = 0:=λ m=>by rw [← Bv m (E+n),hc,Bg _ _ (by omega)]
 have z2 : ∀ j,cf j Lω = 0:=λ j=>by
   by_cases hj : j < E
   · rw [← Br E j (by omega) Lω hE,← hc,Bm _ _ (by omega)]
   · exact Bb _ _ (λ m hm=>by have:=Cc Lω m hm;omega)
 by_cases ha : g.a = 0
 · have hc : g.c ≠ 0:=λ e=>by have:=g.det_eq;rw [ha,e] at this;grind
   rw [R4 F hF g hc,hω,Cf _ _ z2];grind
 · rw [R3 F hF g ha,hχ,Cf _ _ z1];grind
def Dm : BMinusProj (LM n) n where
 func:=⟨λ x=>x.1 0,rfl,λ _ _=>rfl,λ _ _=>rfl⟩
 wtH v:=by show cH n 0 * v.1 0 = n * v.1 0;simp [cH];grind
 annF v:=by show cG n 0 * _ = 0;simp [cG]
theorem Ah (x : (LQ n).Carrier) : x.1 0 = es x SL2.one:=by
 unfold es;rw [Bs,As _ 0 (n+1) (by omega) (λ k _ hk=>by
   rw [show k = (k - 1) + 1 by omega,show SL2.one.b = 0 from rfl,Af];grind)]
 show _ = x.1 0 * 1 * ratPow 1 (n - 0);rw [Ax];grind
end T
end OMA.S_mo_430721.Pf
open OMA.S_mo_430721 OMA.S_mo_430721.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_430721.main := by
 intro n
 refine ⟨VM n,LM n,LM n,v0,Ds n,es,λ W w=>?_,λ y=>⟨Cm y,Ae y⟩,
   ⟨dl 0,λ h=>?_⟩,Cx,Da,Ap,λ F hF=>?_,⟨Dm,λ x=>Ah x,?_⟩,
   ⟨⟨⟨λ y=>y,rfl,λ _ _=>rfl,λ _ _=>rfl⟩,λ _=>rfl,λ _=>rfl,λ _=>rfl⟩,
    ⟨⟨λ y=>y,rfl,λ _ _=>rfl,λ _ _=>rfl⟩,λ _=>rfl,λ _=>rfl,λ _=>rfl⟩,
    λ _=>rfl,λ _=>rfl⟩,
   ⟨De,Cr,Be,Bp,Bt⟩,Cu,λ hn F hF g=>Dg F hF hn g⟩
 · obtain ⟨f,h1,h2⟩:=Cs w;exact ⟨f,h1,h2⟩
 · have:=congrArg (λ z : (LQ n).Carrier=>z.1 0) h
   exact absurd this (by show ¬ ((if 0 ≤ n then (1:Rat) else 0) = 0);simp)
 · obtain ⟨x,hx⟩:=Ao F hF
   exact ⟨x,hx,λ y hy=>Ay y x (hy.trans hx.symm)⟩
 · exact ⟨⟨λ k=>if k = 0 then 1 else 0,λ k hk=>by grind⟩,by show ¬ ((if 0 = 0 then (1:Rat) else 0) = 0);simp⟩
