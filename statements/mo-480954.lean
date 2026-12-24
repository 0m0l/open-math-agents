import Mathlib.Init

/-!
# Singular / Étale Cohomology Isomorphisms vs Picard and Brauer Groups (mo-480954)

Given a morphism $f : X \to Y$ of varieties inducing isomorphisms on $H^i_{\mathrm{sing}}(f)$
for $0 \le i \le 3$ (or on prime-to-$p$ étale cohomology $H^i_{\mathrm{ét}}(f, \mu_n)$ in
characteristic $p > 0$), this file formalizes the complete answer from first principles:
1. **Exponential sequence & Five-Lemma**: Exact hypotheses under which $H^i_{\mathbb{Z}}(f)$
   and $H^i_{\mathcal{O}}(f)$ force $\operatorname{Pic}(f)$ to be bijective ($i \le 2$ suffices)
   and $H^2_{\mathcal{O}^*}(f)$ as well as its torsion subgroup $\operatorname{Br}'(f)$ to be
   bijective ($i = 3$ is used here).
2. **Hodge filtration strictness & non-Du Bois counterexample**: Any strictly filtered
   bijection induces a bijection on $\operatorname{Gr}^0_F$ (giving $H^i(-, \mathcal{O})(f)$
   bijective for proper Du Bois / smooth projective varieties), whereas an explicit
   cuspidal-curve exponential sequence has $H^i_{\mathrm{sing}}(f)$ bijective for $i = 1, 2, 3$
   with both $H^1(-, \mathcal{O})(f)$ and $\operatorname{Pic}(f)$ failing injectivity.
3. **Characteristic $p > 0$ Kummer bridge & unique prime-to-$p$-divisibility**: Any abelian
   group homomorphism inducing bijections on $n$-torsion and mod-$n$ quotients for all
   $\gcd(n, p) = 1$ has uniquely prime-to-$p$-divisible kernel and cokernel; moreover, a
   morphism of Kummer sequences with bijective $U/n$, $H^1_{\mathrm{ét}}(-, \mu_n)$,
   $H^2_{\mathrm{ét}}(-, \mu_n)$ and injective $\operatorname{Br}'[n]$ yields mod-$n$
   bijectivity of $\operatorname{Pic}(f)$.
4. **Sharpness in characteristic $p > 0$**: Both the Frobenius pullback $\psi_p(m) = p m$ on
   $\operatorname{Pic}(\mathbb{P}^1) = \mathbb{Z}$ (smooth projective!) and the cuspidal
   pullback $\varphi_p(m, x) = m$ on $\mathbb{Z} \times \mathbb{F}_p \to \mathbb{Z}$ are
   mod-$n$ bijective for all $\gcd(n, p) = 1$, yet have nontrivial $p$-torsion cokernel
   and kernel respectively.
-/

namespace OMA.S_mo_480954

/-! ### Part 1: Abelian Groups, Homomorphisms, Exactness, and Torsion -/

structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  add_left_neg : ∀ a : Carrier, add (neg a) a = zero

def abSub (G : AbGrp) (a b : G.Carrier) : G.Carrier :=
  G.add a (G.neg b)

def abNsmul (G : AbGrp) : Nat → G.Carrier → G.Carrier
  | 0, _ => G.zero
  | n + 1, x => G.add (abNsmul G n x) x

structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

def IsInj {A B : AbGrp} (f : AbHom A B) : Prop :=
  ∀ x y : A.Carrier, f.toFun x = f.toFun y → x = y

def IsSurj {A B : AbGrp} (f : AbHom A B) : Prop :=
  ∀ y : B.Carrier, ∃ x : A.Carrier, f.toFun x = y

def IsBij {A B : AbGrp} (f : AbHom A B) : Prop :=
  IsInj f ∧ IsSurj f

def IsExactAt {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ x : A.Carrier, g.toFun (f.toFun x) = C.zero) ∧
  (∀ y : B.Carrier, g.toFun y = C.zero → ∃ x : A.Carrier, f.toFun x = y)

def IsTorsion (G : AbGrp) (x : G.Carrier) : Prop :=
  ∃ n : Nat, n > 0 ∧ abNsmul G n x = G.zero

def IsTorsBij {A B : AbGrp} (f : AbHom A B) : Prop :=
  (∀ x y : A.Carrier, IsTorsion A x → IsTorsion A y → f.toFun x = f.toFun y → x = y) ∧
  (∀ y : B.Carrier, IsTorsion B y → ∃ x : A.Carrier, IsTorsion A x ∧ f.toFun x = y)

/-! ### Part 2: Morphism of Exponential Cohomology Sequences -/

/-- A morphism of exponential cohomology long exact sequences induced by $f : X \to Y$:
    $$H^1_{\mathbb{Z}} \to H^1_{\mathcal{O}} \to \operatorname{Pic} \to H^2_{\mathbb{Z}} \to
      H^2_{\mathcal{O}} \to H^2_{\mathcal{O}^*} \to H^3_{\mathbb{Z}} \to H^3_{\mathcal{O}}.$$ -/
structure ExpSeqMor where
  H1Z_Y : AbGrp
  H1O_Y : AbGrp
  Pic_Y : AbGrp
  H2Z_Y : AbGrp
  H2O_Y : AbGrp
  H2Os_Y : AbGrp
  H3Z_Y : AbGrp
  H3O_Y : AbGrp
  H1Z_X : AbGrp
  H1O_X : AbGrp
  Pic_X : AbGrp
  H2Z_X : AbGrp
  H2O_X : AbGrp
  H2Os_X : AbGrp
  H3Z_X : AbGrp
  H3O_X : AbGrp
  y1 : AbHom H1Z_Y H1O_Y
  y2 : AbHom H1O_Y Pic_Y
  y3 : AbHom Pic_Y H2Z_Y
  y4 : AbHom H2Z_Y H2O_Y
  y5 : AbHom H2O_Y H2Os_Y
  y6 : AbHom H2Os_Y H3Z_Y
  y7 : AbHom H3Z_Y H3O_Y
  x1 : AbHom H1Z_X H1O_X
  x2 : AbHom H1O_X Pic_X
  x3 : AbHom Pic_X H2Z_X
  x4 : AbHom H2Z_X H2O_X
  x5 : AbHom H2O_X H2Os_X
  x6 : AbHom H2Os_X H3Z_X
  x7 : AbHom H3Z_X H3O_X
  exY1 : IsExactAt y1 y2
  exY2 : IsExactAt y2 y3
  exY3 : IsExactAt y3 y4
  exY4 : IsExactAt y4 y5
  exY5 : IsExactAt y5 y6
  exY6 : IsExactAt y6 y7
  exX1 : IsExactAt x1 x2
  exX2 : IsExactAt x2 x3
  exX3 : IsExactAt x3 x4
  exX4 : IsExactAt x4 x5
  exX5 : IsExactAt x5 x6
  exX6 : IsExactAt x6 x7
  fH1Z : AbHom H1Z_Y H1Z_X
  fH1O : AbHom H1O_Y H1O_X
  fPic : AbHom Pic_Y Pic_X
  fH2Z : AbHom H2Z_Y H2Z_X
  fH2O : AbHom H2O_Y H2O_X
  fH2Os : AbHom H2Os_Y H2Os_X
  fH3Z : AbHom H3Z_Y H3Z_X
  fH3O : AbHom H3O_Y H3O_X
  sq1 : ∀ a, fH1O.toFun (y1.toFun a) = x1.toFun (fH1Z.toFun a)
  sq2 : ∀ a, fPic.toFun (y2.toFun a) = x2.toFun (fH1O.toFun a)
  sq3 : ∀ a, fH2Z.toFun (y3.toFun a) = x3.toFun (fPic.toFun a)
  sq4 : ∀ a, fH2O.toFun (y4.toFun a) = x4.toFun (fH2Z.toFun a)
  sq5 : ∀ a, fH2Os.toFun (y5.toFun a) = x5.toFun (fH2O.toFun a)
  sq6 : ∀ a, fH3Z.toFun (y6.toFun a) = x6.toFun (fH2Os.toFun a)
  sq7 : ∀ a, fH3O.toFun (y7.toFun a) = x7.toFun (fH3Z.toFun a)

/-! ### Part 3: Strict Hodge Filtration on $H^i(-, \mathbb{C})$ -/

/-- A subgroup $F^1 \subseteq V$ modeling the first step of the descending Hodge filtration,
    with $H^i(-, \mathcal{O}) \cong \operatorname{Gr}^0_F H^i(-, \mathbb{C}) = V / F^1$. -/
structure FilteredAbGrp where
  ambient : AbGrp
  F1 : ambient.Carrier → Prop
  F1_zero : F1 ambient.zero
  F1_add : ∀ x y, F1 x → F1 y → F1 (ambient.add x y)
  F1_neg : ∀ x, F1 x → F1 (ambient.neg x)

def Gr0Rel (V : FilteredAbGrp) (x y : V.ambient.Carrier) : Prop :=
  V.F1 (abSub V.ambient x y)

def Gr0 (V : FilteredAbGrp) : Type :=
  Quot (Gr0Rel V)

structure StrictFilteredHom (W V : FilteredAbGrp) where
  map : AbHom W.ambient V.ambient
  pres_F1 : ∀ w, W.F1 w → V.F1 (map.toFun w)
  strict_F1 : ∀ w, V.F1 (map.toFun w) → ∃ w', W.F1 w' ∧ map.toFun w' = map.toFun w

/-! ### Part 4: Characteristic $p > 0$ — Mod-$n$ Bijectivity, Kummer Sequences & Divisibility -/

def InImN (G : AbGrp) (n : Nat) (x : G.Carrier) : Prop :=
  ∃ y : G.Carrier, abNsmul G n y = x

/-- A homomorphism $\varphi : A \to B$ is mod-$n$ bijective if it induces bijections on
    $n$-torsion $A[n] \to B[n]$ and on mod-$n$ quotients $A/nA \to B/nB$. -/
def IsModNBij {A B : AbGrp} (φ : AbHom A B) (n : Nat) : Prop :=
  (∀ x : A.Carrier, abNsmul A n x = A.zero → φ.toFun x = B.zero → x = A.zero) ∧
  (∀ y : B.Carrier, abNsmul B n y = B.zero →
    ∃ x : A.Carrier, abNsmul A n x = A.zero ∧ φ.toFun x = y) ∧
  (∀ x : A.Carrier, InImN B n (φ.toFun x) → InImN A n x) ∧
  (∀ y : B.Carrier, ∃ x : A.Carrier, InImN B n (abSub B y (φ.toFun x)))

/-- Both $\ker(\varphi)$ and $\operatorname{coker}(\varphi)$ are uniquely $n$-divisible. -/
def HasUniqNDivKerCoker {A B : AbGrp} (φ : AbHom A B) (n : Nat) : Prop :=
  (∀ x : A.Carrier, φ.toFun x = B.zero → abNsmul A n x = A.zero → x = A.zero) ∧
  (∀ x : A.Carrier, φ.toFun x = B.zero →
    ∃ x' : A.Carrier, φ.toFun x' = B.zero ∧ abNsmul A n x' = x) ∧
  (∀ y : B.Carrier, (∃ a : A.Carrier, φ.toFun a = abNsmul B n y) →
    ∃ a : A.Carrier, φ.toFun a = y) ∧
  (∀ y : B.Carrier, ∃ (y' : B.Carrier) (a : A.Carrier),
    B.add (abNsmul B n y') (φ.toFun a) = y)

/-- A morphism of mod-$n$ Kummer short exact sequences in degrees $1$ and $2$:
    $0 \to U/n \to H^1_{\mathrm{ét}}(-, \mu_n) \to \operatorname{Pic}[n] \to 0$ and
    $0 \to \operatorname{Pic}/n \to H^2_{\mathrm{ét}}(-, \mu_n) \to \operatorname{Br}'[n] \to 0$. -/
structure KummerMor (n : Nat) where
  Umod_Y : AbGrp
  H1mu_Y : AbGrp
  Pic_Y : AbGrp
  H2mu_Y : AbGrp
  BrTors_Y : AbGrp
  Umod_X : AbGrp
  H1mu_X : AbGrp
  Pic_X : AbGrp
  H2mu_X : AbGrp
  BrTors_X : AbGrp
  fUmod : AbHom Umod_Y Umod_X
  fH1mu : AbHom H1mu_Y H1mu_X
  fPic : AbHom Pic_Y Pic_X
  fH2mu : AbHom H2mu_Y H2mu_X
  fBrTors : AbHom BrTors_Y BrTors_X
  iY1 : AbHom Umod_Y H1mu_Y
  qY1 : AbHom H1mu_Y Pic_Y
  iX1 : AbHom Umod_X H1mu_X
  qX1 : AbHom H1mu_X Pic_X
  iY2 : AbHom Pic_Y H2mu_Y
  qY2 : AbHom H2mu_Y BrTors_Y
  iX2 : AbHom Pic_X H2mu_X
  qX2 : AbHom H2mu_X BrTors_X
  -- Degree-1 Kummer exactness: 0 → U/n → H¹(μ_n) → Pic[n] → 0
  k1Y_im_tors : ∀ h, abNsmul Pic_Y n (qY1.toFun h) = Pic_Y.zero
  k1Y_surj_tors : ∀ a, abNsmul Pic_Y n a = Pic_Y.zero → ∃ h, qY1.toFun h = a
  k1Y_exact : IsExactAt iY1 qY1
  k1X_im_tors : ∀ h, abNsmul Pic_X n (qX1.toFun h) = Pic_X.zero
  k1X_surj_tors : ∀ a, abNsmul Pic_X n a = Pic_X.zero → ∃ h, qX1.toFun h = a
  k1X_exact : IsExactAt iX1 qX1
  -- Degree-2 Kummer exactness: 0 → Pic/n → H²(μ_n) → Br'[n] → 0
  k2Y_ker : ∀ a, iY2.toFun a = H2mu_Y.zero ↔ InImN Pic_Y n a
  k2Y_exact : IsExactAt iY2 qY2
  k2X_ker : ∀ a, iX2.toFun a = H2mu_X.zero ↔ InImN Pic_X n a
  k2X_exact : IsExactAt iX2 qX2
  -- Commuting squares
  sq1a : ∀ u, fH1mu.toFun (iY1.toFun u) = iX1.toFun (fUmod.toFun u)
  sq1b : ∀ h, fPic.toFun (qY1.toFun h) = qX1.toFun (fH1mu.toFun h)
  sq2a : ∀ a, fH2mu.toFun (iY2.toFun a) = iX2.toFun (fPic.toFun a)
  sq2b : ∀ h, fBrTors.toFun (qY2.toFun h) = qX2.toFun (fH2mu.toFun h)

/-! ### Part 5: Concrete Abelian Groups & Characteristic-$p$ Counterexamples -/

def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg

def zmodAbGrp (p : Nat) (hp : p ≥ 2) : AbGrp where
  Carrier := Fin p
  zero := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hp⟩
  add := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
  neg := fun a => ⟨(p - a.val % p) % p, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
  add_assoc := fun a b c => by
    apply Fin.ext
    show ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := fun a b => by
    apply Fin.ext
    show (a.val + b.val) % p = (b.val + a.val) % p
    rw [Nat.add_comm]
  zero_add := fun a => by
    apply Fin.ext
    show (0 + a.val) % p = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_left_neg := fun a => by
    apply Fin.ext
    show ((p - a.val % p) % p + a.val) % p = 0
    rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.isLt,
        Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

def prodAbGrp (A B : AbGrp) : AbGrp where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add := fun x y => (A.add x.1 y.1, B.add x.2 y.2)
  neg := fun x => (A.neg x.1, B.neg x.2)
  add_assoc := fun x y z => Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  add_comm := fun x y => Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)
  zero_add := fun x => Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  add_left_neg := fun x => Prod.ext (A.add_left_neg x.1) (B.add_left_neg x.2)

/-- Smooth projective Frobenius pullback $\operatorname{Pic}(F) : \mathbb{Z} \to \mathbb{Z}$,
    $m \mapsto p \cdot m$, for $F : \mathbb{P}^1_{\overline{\mathbb{F}}_p} \to \mathbb{P}^1_{\overline{\mathbb{F}}_p}$. -/
def frobPicHom (p : Nat) : AbHom intAbGrp intAbGrp where
  toFun := fun m => Int.mul (p : Int) m
  map_add := fun x y => Int.mul_add (p : Int) x y

/-- Cuspidal curve normalization pullback $\operatorname{Pic}(f) : \mathbb{Z} \times \mathbb{F}_p \to \mathbb{Z}$,
    $(m, x) \mapsto m$. -/
def cuspPicHom (p : Nat) (hp : p ≥ 2) : AbHom (prodAbGrp intAbGrp (zmodAbGrp p hp)) intAbGrp where
  toFun := fun z => z.1
  map_add := fun _ _ => rfl

/-! ### Main Theorem -/

/-- Complete answer to `mo-480954`:
    1. **Exponential sequence**: In any `ExpSeqMor`,
       (a) `IsSurj fH1Z`, `IsBij fH1O`, `IsBij fH2Z`, `IsInj fH2O` imply `IsBij fPic`
           (degree 3 is not needed for $\operatorname{Pic}$);
       (b) `IsSurj fH2Z`, `IsBij fH2O`, `IsBij fH3Z`, `IsInj fH3O` imply `IsBij fH2Os`
           and `IsTorsBij fH2Os` ($\operatorname{Br}'(f)$ bijective).
    2. **Hodge filtration strictness & non-Du Bois failure**:
       (a) Any strictly filtered bijection $T : W \to V$ induces a bijection
           $\operatorname{Gr}^0_F(W) \to \operatorname{Gr}^0_F(V)$;
       (b) There exists an explicit `ExpSeqMor` (normalization of a cuspidal cubic) where
           `fH1Z`, `fH2Z`, `fH3Z` are all bijective yet neither `fH1O` nor `fPic` is injective.
    3. **Characteristic $p > 0$ Kummer bridge & unique prime-to-$p$-divisibility**:
       (a) For any `φ : AbHom A B` and $n \ge 1$, `IsModNBij φ n → HasUniqNDivKerCoker φ n`;
       (b) In any `KummerMor n`, if `fUmod`, `fH1mu`, `fH2mu` are bijective and `fBrTors` is
           injective, then `IsModNBij fPic n` (and hence `HasUniqNDivKerCoker fPic n`).
    4. **Sharpness in characteristic $p > 0$**: For every $p \ge 2$, both `frobPicHom p`
       (smooth projective Frobenius on $\mathbb{P}^1$) and `cuspPicHom p hp` (cuspidal
       normalization) satisfy `IsModNBij` for all $n \ge 1$ with `Nat.gcd n p = 1`, yet
       `frobPicHom p` is not surjective and `cuspPicHom p hp` is not injective. -/
theorem main :
    (∀ E : ExpSeqMor,
      (IsSurj E.fH1Z → IsBij E.fH1O → IsBij E.fH2Z → IsInj E.fH2O → IsBij E.fPic) ∧
      (IsSurj E.fH2Z → IsBij E.fH2O → IsBij E.fH3Z → IsInj E.fH3O →
        IsBij E.fH2Os ∧ IsTorsBij E.fH2Os)) ∧
    ((∀ (W V : FilteredAbGrp) (T : StrictFilteredHom W V),
        IsBij T.map →
        ∃ (grMap : Gr0 W → Gr0 V),
          (∀ w, grMap (Quot.mk _ w) = Quot.mk _ (T.map.toFun w)) ∧
          (∀ x y, grMap x = grMap y → x = y) ∧
          (∀ y, ∃ x, grMap x = y)) ∧
      (∃ E : ExpSeqMor,
        IsBij E.fH1Z ∧ IsBij E.fH2Z ∧ IsBij E.fH3Z ∧ ¬ IsInj E.fH1O ∧ ¬ IsInj E.fPic)) ∧
    ((∀ {A B : AbGrp} (φ : AbHom A B) (n : Nat),
        IsModNBij φ n → HasUniqNDivKerCoker φ n) ∧
      (∀ (n : Nat) (K : KummerMor n),
        IsBij K.fUmod → IsBij K.fH1mu → IsBij K.fH2mu → IsInj K.fBrTors →
        IsModNBij K.fPic n ∧ HasUniqNDivKerCoker K.fPic n)) ∧
    (∀ (p : Nat) (hp : p ≥ 2),
      (∀ n : Nat, n > 0 → Nat.gcd n p = 1 → IsModNBij (frobPicHom p) n) ∧
      ¬ IsSurj (frobPicHom p) ∧
      (∀ n : Nat, n > 0 → Nat.gcd n p = 1 → IsModNBij (cuspPicHom p hp) n) ∧
      ¬ IsInj (cuspPicHom p hp)) := by
  sorry

end OMA.S_mo_480954
