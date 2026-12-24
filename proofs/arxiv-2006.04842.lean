import OMAStatements.S_arxiv_2006_04842

namespace Arxiv200604842

section Definitions

variable {ι R M N : Type} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- A simple root `p` of a base `b` of a root pairing `P` is cominuscule if every positive root
has `p`-coordinate equal to `0` or `1` in the integral simple-root basis attached to `b`. -/
def IsCominuscule (b : P.Base) (p : b.support) : Prop :=
  ∀ i : ι, b.IsPos i →
    b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) p = 0 ∨
    b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) p = 1

/-- The positive inversion set `{a in Phi^+ | w(a) notin Phi^+}` of a Weyl group element `w`. -/
noncomputable def inversionSet [Fintype ι] (b : P.Base) (w : P.weylGroup) : Finset ι :=
  let _ : DecidablePred b.IsPos := Classical.decPred b.IsPos
  Finset.univ.filter fun i : ι => b.IsPos i ∧ ¬ b.IsPos (w.1.indexEquiv i)

/-- The Coxeter length `l(w) = |{a in Phi^+ | w(a) notin Phi^+}|` of a Weyl group element `w`. -/
noncomputable def weylLength [Fintype ι] (b : P.Base) (w : P.weylGroup) : ℕ :=
  (inversionSet b w).card

/-- Membership in the minimal parabolic coset set `W^P` attached to the maximal parabolic subgroup
omitting a single simple root `p` of `b`: `w(a_j) in Phi^+` for all `j in b.support` with
`j != p`. -/
def IsMinCosetRep (b : P.Base) (p : b.support) (w : P.weylGroup) : Prop :=
  ∀ j : b.support, j ≠ p → b.IsPos (w.1.indexEquiv j.1)

/-- The Chevalley first-Chern-class cap product `c_1(L_{-a}) cap -` on the Schubert homology
free `Z`-module `P.weylGroup ->_0 Z` of `G/B`, mapping `[X_u^B]` to the sum of
`<a, beta^v> [X_{u s_beta}^B]` over all positive roots `beta` with `l(u s_beta) + 1 = l(u)`. -/
noncomputable def chevalleyCap [Fintype ι] [P.IsCrystallographic] (b : P.Base) (a : ι) :
    (P.weylGroup →₀ ℤ) →ₗ[ℤ] (P.weylGroup →₀ ℤ) :=
  let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
  let _ : DecidablePred b.IsPos := Classical.decPred b.IsPos
  Finsupp.linearCombination ℤ fun u : P.weylGroup =>
    (Finset.univ.filter fun β : ι =>
      b.IsPos β ∧ weylLength b (u * RootPairing.weylGroup.ofIdx P β) + 1 = weylLength b u).sum
      fun β : ι =>
        P.pairingIn ℤ a β • Finsupp.single (u * RootPairing.weylGroup.ofIdx P β) (1 : ℤ)

/-- Sequential application of `prod_{a in L} (1 + c_1(L_{-a}))` to a Schubert cycle in `G/B`. -/
noncomputable def chernListCap [Fintype ι] [P.IsCrystallographic] (b : P.Base) (L : List ι)
    (z : P.weylGroup →₀ ℤ) : P.weylGroup →₀ ℤ :=
  L.foldr (fun a acc => acc + chevalleyCap b a acc) z

/-- The proper pushforward `pi_* : A_*(G/B) -> A_*(G/P)` along `G/B -> G/P`, preserving `[X_u^B]`
for minimal coset representatives `u in W^P` and annihilating all other Schubert classes. -/
noncomputable def parabolicPush (b : P.Base) (p : b.support) :
    (P.weylGroup →₀ ℤ) →ₗ[ℤ] (P.weylGroup →₀ ℤ) :=
  let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
  let _ : DecidablePred (IsMinCosetRep b p) := Classical.decPred (IsMinCosetRep b p)
  Finsupp.linearCombination ℤ fun u : P.weylGroup =>
    if IsMinCosetRep b p u then Finsupp.single u (1 : ℤ) else 0

/-- The Mather class `c_Ma(X_w^P) = pi_*(prod_{a in I(w)} (1 + c_1(L_{-a})) cap [X_w^B])` of a
cominuscule Schubert variety `X_w^P` (`w in W^P`), expressed in the Schubert basis of `A_*(G/P)`
by the cominuscule conormal-bundle formula of Mihalcea and Singh. -/
noncomputable def matherClass [Fintype ι] [P.IsCrystallographic] (b : P.Base) (p : b.support)
    (w : P.weylGroup) : P.weylGroup →₀ ℤ :=
  let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
  parabolicPush b p (chernListCap b (inversionSet b w).toList (Finsupp.single w (1 : ℤ)))

/-- The degree-generating polynomial `sum_v c_v x^{l(v)} in Z[x]` of a Schubert cycle `c`. -/
noncomputable def schubertPolynomial [Fintype ι] (b : P.Base)
    (c : P.weylGroup →₀ ℤ) : Polynomial ℤ :=
  c.sum fun v a => Polynomial.C a * Polynomial.X ^ weylLength b v

/-- The Mather polynomial `M_w(x) = sum_{v in W^P} a_{w,v} x^{l(v)} in Z[x]` of `X_w^P`. -/
noncomputable def matherPolynomial [Fintype ι] [P.IsCrystallographic] (b : P.Base)
    (p : b.support) (w : P.weylGroup) : Polynomial ℤ :=
  schubertPolynomial b (matherClass b p w)

/-- Strict coefficient positivity of `f in Z[x]` on degrees `0, 1, ..., d`. -/
def HasPositiveCoeffs (d : ℕ) (f : Polynomial ℤ) : Prop :=
  ∀ k : ℕ, k ≤ d → 0 < f.coeff k

/-- Unimodality of `f in Z[x]` on degrees `0, 1, ..., d`: `a_0 <= ... <= a_m >= ... >= a_d` for
some `m <= d`. -/
def IsUnimodal (d : ℕ) (f : Polynomial ℤ) : Prop :=
  ∃ m : ℕ, m ≤ d ∧
    (∀ i j : ℕ, i ≤ j → j ≤ m → f.coeff i ≤ f.coeff j) ∧
    (∀ i j : ℕ, m ≤ i → i ≤ j → j ≤ d → f.coeff j ≤ f.coeff i)

/-- Log-concavity of `f in Z[x]` on degrees `0, 1, ..., d`: `a_i^2 >= a_{i-1} a_{i+1}` for all
`1 <= i <= d - 1`. -/
def IsLogConcave (d : ℕ) (f : Polynomial ℤ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i + 1 ≤ d → f.coeff (i - 1) * f.coeff (i + 1) ≤ f.coeff i ^ 2

/-- Conjecture 9.9(a) (published Conjecture 8.9(a)) of Leonardo C. Mihalcea and Rahul Singh: for
every cominuscule space `G/P` and every `w in W^P`, the Mather polynomial `M_w` has strictly
positive coefficients and is unimodal. -/
def MihalceaSinghUnimodalityConjecture : Prop :=
  ∀ (ι M N : Type) [Fintype ι] [Nonempty ι]
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (P : RootPairing ι ℚ M N) [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible]
    (b : P.Base) (p : b.support),
    IsCominuscule b p →
    ∀ w : P.weylGroup, IsMinCosetRep b p w →
      HasPositiveCoeffs (weylLength b w) (matherPolynomial b p w) ∧
      IsUnimodal (weylLength b w) (matherPolynomial b p w)

end Definitions

noncomputable section
open Module (Dual End)
open Equiv (Perm ofBijective)
open Nat (beq ble)
open Function (Injective Bijective Surjective)
open Finsupp (linearCombination)
open Finset (range univ card_le_card)
open Polynomial (C X)
open Fintype (card)
open List (finRange ofFn nodup_finRange foldr_cons nodup_cons length_cons)
open Fin (sum_univ_add sum_univ_def last val_last sum_univ_castSucc sum_univ_succ
  sum_univ_eq_sum_range)
open RootPairing.weylGroup (ofIdx)
open Bool (false_eq_true)
open Nat (choose_zero_right choose_one_right choose_symm)
open Finsupp (linearCombination_single smul_single' single_add sum_single_index)
open Finset (mem_univ card_singleton)
open Polynomial (finset_sum_coeff coeff_C_mul coeff_X_pow coeff_add)
open Subtype (val_injective)
open LinearMap (ext_ring)
open Int (ofNat negSucc)
open SetLike (val_smul)
open Bool (or_eq_true_iff)
open Function (iterate_zero_apply iterate_succ_apply iterate_succ_apply')
open Finset (sum_range_add card_pair)
open Nat (choose_self mod_lt reduceAdd choose_succ_succ)
open Equiv (ofBijective_apply)
open Fin (castSucc)
open Polynomial (coeff_monomial)
open LinearMap (map_smul_of_tower)
open Fintype (bijective_iff_injective_and_card)
section Aliases
private theorem LP (k : ℕ) : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k
private theorem LQ {a c : ℕ} (h : a < c) : a % c = a := Nat.mod_eq_of_lt h
private theorem LR (m k : ℕ) : k * (m / k) + m % k = m := Nat.div_add_mod m k
private theorem LS {α β} {a c : α} (f : α → β) (h : a = c) : f a = f c := congrArg f h
private theorem LU {α β γ} (f : α → β → γ) {a c} {x y} (h : a = c) (g : x = y) :
 f a x = f c y := congrArg₂ f h g
private theorem V {α β} [AddCommMonoid β] {s t : Finset α} {f g : α → β} (h : s = t)
 (e : ∀ x ∈ t, f x = g x) : s.sum f = t.sum g := Finset.sum_congr h e
private theorem LB {k} {a c : Fin k} (h : a.1 = c.1) : a = c := Fin.ext h
private theorem LC {k} {a c : Fin k} : a = c ↔ a.1 = c.1 := Fin.ext_iff
private theorem LD {α} {p : α → Prop} {a c : Subtype p} (h : a.1 = c.1) : a = c := Subtype.ext h
private theorem LF {a c : ℕ} : ble a c = true ↔ a ≤ c := Nat.ble_eq.to_iff
private theorem LG {a c : Bool} : (a && c) = true ↔ a = true ∧ c = true := Bool.and_eq_true_iff
private theorem LH {a : Bool} : a = false ↔ a ≠ true := Bool.eq_false_iff
private theorem LI {F α β} [FunLike F α β] {f g : F} (h : f = g) (x : α) :
 f x = g x := DFunLike.congr_fun h x
private theorem LJ {G} [AddGroup G] {a c : G} (h : a - c = 0) : a = c := eq_of_sub_eq_zero h
private theorem LK {α} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α} :
 a ∈ s.filter p ↔ a ∈ s ∧ p a := Finset.mem_filter
private theorem LL {k a : ℕ} : a ∈ range k ↔ a < k := Finset.mem_range
private theorem LM {c : Prop} {d : Decidable c} {α} {t e : α} (h : c) :
 @ite α c d t e = t := @if_pos c d h α t e
private theorem LN {R M P} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid P] [Module R M]
 [Module R P] (c : R) (f : M →ₗ[R] P) (x : M) : (c • f) x = c • f x := rfl
private theorem LO {c : Prop} {d : Decidable c} {α} {t e : α} (h : ¬c) :
 @ite α c d t e = e := @if_neg c d h α t e
private theorem M3 {R M} [Semiring R] [AddCommMonoid M] [Module R M] (f g : End R M)
 (x : M) : (f * g) x = f (g x) := rfl
private theorem M4 {R M P} [Semiring R] [AddCommMonoid M] [AddCommGroup P] [Module R M]
 [Module R P] (f g : M →ₗ[R] P) (x : M) : (f - g) x = f x - g x := rfl
private theorem M5 {α M R} [Semiring R] [AddCommMonoid M] [Module R M] (v : α → M) (a : α)
 (c : R) : linearCombination R v (Finsupp.single a c) = c • v a :=
 linearCombination_single ..
private theorem M6 {β} [AddCommMonoid β] (f : ℕ → β) (k : ℕ) :
 (range (k + 1)).sum f = (range k).sum f + f k := Finset.sum_range_succ f k
private theorem M7 {ι β} [AddCommMonoid β] {s : Finset ι} {f g : ι → β} :
 s.sum (fun x => f x + g x) = s.sum f + s.sum g := Finset.sum_add_distrib
private theorem M8 {ι R M} [Semiring R] [AddCommMonoid M] [Module R M] {s : Finset ι}
 {f : ι → M} {r : R} : r • s.sum f = s.sum (fun x => r • f x) := Finset.smul_sum
private theorem M9 {F R M P} [Monoid R] [MulAction R M] [MulAction R P] [FunLike F M P]
 [MulActionHomClass F R M P] (f : F) (c : R) (x : M) : f (c • x) = c • f x := map_smul f c x
private theorem MA {ι β γ F} [AddCommMonoid β] [AddCommMonoid γ] [FunLike F β γ]
 [AddMonoidHomClass F β γ] (g : F) (f : ι → β) (s : Finset ι) :
 g (s.sum f) = s.sum (fun x => g (f x)) := map_sum g f s
private theorem MB {M P F} [Add M] [Add P] [FunLike F M P] [AddHomClass F M P] (f : F)
 (a c : M) : f (a + c) = f a + f c := map_add f a c
private theorem MC {R M} [Monoid R] [MulAction R M] (a c : R) (x : M) :
 a • c • x = (a * c) • x := smul_smul a c x
private theorem MD {R} [Mul R] (a c : R) : a • c = a * c := rfl
private theorem ME {R S} [Monoid R] [Mul S] [MulAction R S] [IsScalarTower R S S]
 [SMulCommClass R S S] (r : R) (x y : S) : x * r • y = r • (x * y) := mul_smul_comm r x y
private theorem MF {R M} [Monoid R] [MulAction R M] (x : M) : (1 : R) • x = x := one_smul R x
private theorem MG {R M} [Zero M] [SMulZeroClass R M] (a : R) : a • (0 : M) = 0 := smul_zero a
private theorem MH {R M} [AddZeroClass M] [DistribSMul R M] (a : R) (x y : M) :
 a • (x + y) = a • x + a • y := smul_add a x y
private theorem MI {G} [Semigroup G] (a b c : G) : a * b * c = a * (b * c) := mul_assoc a b c
private theorem MJ {G} [CommMagma G] (a c : G) : a * c = c * a := mul_comm a c
private theorem MK {M} [MulOneClass M] (a : M) : a * 1 = a := mul_one a
private theorem ML {M} [MulOneClass M] (a : M) : 1 * a = a := one_mul a
private theorem MM {M} [MulZeroClass M] (a : M) : a * 0 = 0 := mul_zero a
private theorem MN {R} [Distrib R] (a b c : R) : a * (b + c) = a * b + a * c := mul_add a b c
private theorem MO {G} [AddSemigroup G] (a b c : G) : a + b + c = a + (b + c) := add_assoc a b c
private theorem MP {G} [AddCommMagma G] (a c : G) : a + c = c + a := add_comm a c
private theorem MQ {M} [AddZeroClass M] (a : M) : a + 0 = a := add_zero a
private theorem MR {M} [AddZeroClass M] (a : M) : 0 + a = a := zero_add a
private theorem MS {G} [SubNegMonoid G] (a c : G) : a - c = a + -c := sub_eq_add_neg a c
private theorem MT {M} [Monoid M] (a : M) (k : ℕ) : a ^ (k + 1) = a * a ^ k := pow_succ' a k
private theorem MU {M} [Monoid M] (a : M) (k m : ℕ) : a ^ (k + m) = a ^ k * a ^ m :=
 pow_add a k m
private theorem MV {M} [Monoid M] (a : M) : a ^ 0 = 1 := pow_zero a
end Aliases
section GeneralTheory
open Finset Finsupp RootPairing weylGroup
private theorem HU {α β} [AddCommMonoid β] {s : Finset α} {f g : α → β} (h : ∀ x ∈ s, f x = g x) :
 ∑ x ∈ s, f x = ∑ x ∈ s, g x:=sum_congr rfl h
private theorem FH {α} {p : α → Prop} [DecidablePred p] {s : Finset α} {a} (h : a ∈ s.filter p) :
 p a:=(mem_filter.mp h).2
private theorem Gk {a c : ℤ} (h : (a : ℚ) = c) : a = c:=Int.cast_injective h
private theorem G2 {a c} (h : (a && c) = true) : a = true∧c = true:=Bool.and_eq_true_iff.1 h
private theorem GD {a} (h : ¬a = true) : a = false:=Bool.eq_false_iff.2 h
open LinearMap (smul_apply)
open AddSubmonoidClass (coe_finsetSum)
variable {ι M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
 {P : RootPairing ι ℚ M N}
private def I6 (P : RootPairing ι ℚ M N) (i : ι) : ι:=P.reflectionPerm i i
private theorem IL (i : ι) : P.root (I6 P i) = -P.root i:=by
 have h:=P.reflectionPerm_root i i
 rw[P.root_coroot_two i,two_smul,sub_add_eq_sub_sub,sub_self,zero_sub] at h;exact h.symm
private theorem AE (i : ι) : P.coroot (I6 P i) = -P.coroot i:=by
 have h:=P.reflectionPerm_coroot i i
 rw[P.root_coroot_two i,two_smul,sub_add_eq_sub_sub,sub_self,zero_sub] at h;exact h.symm
private theorem I7 (i : ι) : I6 P (I6 P i) = i:=
 P.root.injective (by rw[IL,IL,neg_neg])
private theorem KX (w : P.weylGroup) (i : ι) : w.1.indexEquiv (I6 P i) = I6 P
 (w.1.indexEquiv i):=
 P.root.injective (by
  rw[← Hom.root_weightMap_apply,IL,map_neg,Hom.root_weightMap_apply,IL])
private theorem Ht (b : P.Base) (i : ι) : b.height i = ∑ j : b.support,
 b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) j:=by
 classical
 let f:ι→ℤ:=fun k=>if h:k∈b.support then b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) ⟨k,h⟩ else 0
 have e:P.root i=∑ k∈b.support,f k•P.root k:= by
  have h:=LS Subtype.val (b.toWeightBasisInt.sum_repr (P.rootSpanMem ℤ i)).symm
  simp only[AddSubmonoidClass.coe_finsetSum,val_smul,Base.coe_toWeightBasisInt_apply] at h
  rw[h,← sum_attach b.support];exact HU fun k _=>by simp[f]
 rw[b.height_eq_sum e,← sum_attach b.support];exact HU fun k _=>by simp[f,k.2]
private theorem Hv (b : P.Base) (i : ι) : b.height (I6 P i) = -b.height i:=by
 rw[Ht,Ht,show P.rootSpanMem ℤ (I6 P i)= -P.rootSpanMem ℤ i
  from LD (IL i),map_neg];simp[Finset.sum_neg_distrib]
private theorem Fu (b : P.Base) {i : ι} {f : ι → ℕ} (h : P.root i = ∑ k ∈ b.support, f k • P.root
 k) (j : b.support) : 0 ≤ b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) j:=by
 classical
 have e:P.rootSpanMem ℤ i=∑ k:b.support,(f k.1:ℤ)•b.toWeightBasisInt k:=LD (by
   simp only[AddSubmonoidClass.coe_finsetSum,val_smul,Base.coe_toWeightBasisInt_apply,h];
    rw[← sum_attach b.support];exact HU fun _ _=>(natCast_zsmul _ _).symm)
 rw[e,MA,finsetSum_apply];refine sum_nonneg fun k _=> ?_
 simp only[map_zsmul,Module.Basis.repr_self,smul_single,MD,MK,single_apply]
 split_ifs<;>omega
private theorem Hw (b : P.Base) (i : ι) : b.IsPos i↔∀ j : b.support, 0 ≤
 b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) j:=by
 refine⟨fun q j=> ?_,fun h=> ?_⟩
 · rcases b.exists_root_eq_sum_nat_or_neg i with ⟨f,_,n | o⟩
   · exact Fu b n j
   · have r:0≤b.height (I6 P i):= by
      rw[Ht];exact sum_nonneg fun k _=>Fu b (by rw[IL,o,neg_neg]) k
     rw[Hv] at r;change 0<b.height i at q;omega
 · change 0<b.height i
   refine lt_of_le_of_ne (by rw[Ht];exact sum_nonneg fun j _=>h j) fun e=> ?_
   have g:=(sum_eq_zero_iff_of_nonneg fun k _=>h k).mp (Ht b i▸e.symm)
   exact P.ne_zero i (LS Subtype.val (show P.rootSpanMem ℤ i=0 from
    b.toWeightBasisInt.repr.injective (Finsupp.ext fun j=>by simp[g j (mem_univ j)])))
private theorem GZ (b : P.Base) (i : ι) : b.IsPos i↔∀ j, 0 ≤ b.toWeightBasisInt.repr
 (P.rootSpanMem ℤ i) j:=Hw b i
private theorem Hu (b : P.Base) (i : ι) : b.height i ≠ 0:=by
 rcases b.exists_root_eq_sum_nat_or_neg i with ⟨f,_,e | g⟩
 · exact ne_of_gt ((GZ b i).mpr (Fu b e))
 · have h:0<b.height (I6 P i):=(GZ b _).mpr (Fu b (by rw[IL,g,neg_neg]))
   rw[Hv] at h;omega
private theorem I8 (b : P.Base) (i : ι) : ¬b.IsPos i↔b.IsPos (I6 P
 i):=
 by have:=Hu b i;change ¬0<b.height i↔0<b.height (I6 P i);rw[Hv];omega
private theorem Fc (b : P.Base) (i : ι) : ¬b.IsPos i↔b.IsPos (I6 P i):=
 I8 b i
private theorem Hy (b : P.Base) (s : b.support) : b.IsPos s.1:=by
 classical
 refine(GZ b _).mpr fun j=> ?_
 rw[show P.rootSpanMem ℤ s.1=b.toWeightBasisInt s from LD (b.coe_toWeightBasisInt_apply
  s).symm,Module.Basis.repr_self,single_apply]
 split_ifs<;>omega
private theorem H5 [P.IsCrystallographic] (b : P.Base) (s : b.support) (i : ι) (j : b.support) (h
 : j ≠ s) : b.toWeightBasisInt.repr (P.rootSpanMem ℤ (P.reflectionPerm s.1 i)) j =
 b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) j:=by
 classical
 have e:P.rootSpanMem ℤ (P.reflectionPerm s.1 i)=P.rootSpanMem ℤ i-P.pairingIn ℤ i
  s.1•b.toWeightBasisInt s:=LD (by
  simp only[AddSubgroupClass.coe_sub,val_smul,Base.coe_toWeightBasisInt_apply,←
   P.reflectionPerm_root,← Int.cast_smul_eq_zsmul ℚ]
  rw[show (P.pairingIn ℤ i s.1:ℚ)=_ from P.algebraMap_pairingIn ℤ i s.1];rfl)
 rw[e,map_sub,map_zsmul,Module.Basis.repr_self,Finsupp.coe_sub,Pi.sub_apply,smul_single,
  MD,MK,single_eq_of_ne h,sub_zero]
private theorem II [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (s :
 b.support) {i : ι} (hi : b.IsPos i) (his : i ≠ s.1) : b.IsPos (P.reflectionPerm s.1 i):=by
 by_cases g:∃ j:b.support,j≠s∧0<b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) j
 · rcases g with ⟨j,o,E⟩;by_contra t
   have D:=(GZ b _).mp ((Fc b _).mp t) j
   rw[show P.rootSpanMem ℤ (I6 P _)= -P.rootSpanMem ℤ _ from LD (IL _),
    map_neg,Finsupp.coe_neg,Pi.neg_apply,H5 b s i j o] at D;omega
 · classical
   exfalso;set c:=b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) s
   have q:P.rootSpanMem ℤ i=c•b.toWeightBasisInt s:=b.toWeightBasisInt.repr.injective (Finsupp.ext
    fun j=>by
     simp only[map_zsmul,Module.Basis.repr_self,smul_single,MD,MK,single_apply]
     split_ifs with h
     · subst h;rfl
     · have :=(GZ b i).mp hi j
       have : ¬0<b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) j:=fun p=>g ⟨j,Ne.symm h,p⟩
       omega)
   have r:P.root i=(c:ℚ)•P.root s.1:= by
    simpa[Base.coe_toWeightBasisInt_apply,← Int.cast_smul_eq_zsmul ℚ] using LS Subtype.val q
   have n: ¬LinearIndependent ℚ ![P.root i,P.root s.1]:=fun y=>by
    have :=Fintype.linearIndependent_iff.1 y ![1,-(c:ℚ)] (by simp[Fin.sum_univ_two,r,neg_smul]) 0;
     norm_num at this
   rcases IsReduced.eq_or_eq_neg (P:=P) i s.1 n with e | e
   · exact his (P.root.injective e)
   · exact(Fc b s.1).mpr (P.root.injective (e.trans (IL s.1).symm)▸hi) (Hy b
      s)
private theorem Gh [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (s : b.support) {i} (hi :
 b.IsPos i) (h : i ≠ s.1) : b.IsPos (P.reflectionPerm s.1 i):=II b s hi h
private theorem KP (i : ι) : ofIdx P i * ofIdx P i = 1:=
 by apply LD;apply Equiv.weightHom_injective P;ext;simp[ofIdx]
private theorem KQ (i : ι) : ofIdx P (I6 P i) = ofIdx P
 i:= by
 apply LD;apply Equiv.weightHom_injective P;ext
 simp[ofIdx,reflection_apply,IL,AE]
private theorem KO (a β : ι) : ofIdx P a * ofIdx P β *
 ofIdx P a = ofIdx P (P.reflectionPerm a β):= by
 apply LD;apply Equiv.weightHom_injective P;ext x
 change P.reflection a (P.reflection β (P.reflection a x))=P.reflection (P.reflectionPerm a β) x
 rw[P.reflection_apply (x:=P.reflection a x),map_sub,
  show P.reflection a (P.reflection a x)=x by simp,M9,
  show P.reflection a (P.root β)=P.root (P.reflectionPerm a β) from P.reflectionPerm_root a β,
  P.reflection_apply];congr 2
 change P.toLinearMap _ _=P.toLinearMap _ (P.coroot _);rw[← P.reflectionPerm_coroot]
 change P.toLinearMap (x-P.toLinearMap x (P.coroot a)•P.root a) _=_
 simp only[map_sub,M9,M4,LN,MD];ring
private theorem Fv (b : P.Base) {u : P.weylGroup} {i : ι} (h : ¬b.IsPos (u.1.indexEquiv i)) :
 b.IsPos ((u * ofIdx P i).1.indexEquiv i):=(KX u i).symm▸(Fc b _).mp h
private theorem G7 (u : P.weylGroup) (i : ι) : u * ofIdx P i * ofIdx P i = u:=by
 rw[MI,KP,MK]
private theorem KS [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b :
 P.Base) (u : P.weylGroup) (s : b.support) (h : b.IsPos (u.1.indexEquiv s.1)) : weylLength b (u *
 ofIdx P s.1) = weylLength b u + 1:=by
 classical
 let D:=Hy b
 let F:P.weylGroup→Finset ι:=fun w=>univ.filter fun i=>b.IsPos i∧ ¬b.IsPos (w.1.indexEquiv i)
 have o:∀ w,weylLength b w=(F w).card:=fun w=>by unfold weylLength inversionSet;congr 1
 rw[o,o,show F (u*ofIdx P s.1)=insert s.1 ((F u).image (P.reflectionPerm s.1)) from Finset.ext fun
  i=>by
   simp only[F,mem_filter,mem_univ,true_and,mem_insert,mem_image]
   change _∧ ¬b.IsPos (u.1.indexEquiv (P.reflectionPerm s.1 i))↔_;by_cases g:i=s.1
   · subst g;refine iff_of_true ⟨D s,fun q=>(Fc b _).mpr (KX u s.1▸q) h⟩ (Or.inl rfl)
   · simp only[g,false_or];exact⟨fun ⟨p,n⟩=>⟨_,⟨Gh b s p g,n⟩,P.reflectionPerm_self s.1 i⟩,fun ⟨
      j,⟨p,n⟩,e⟩=>e▸⟨Gh b s p fun r=>n (r▸h),
        by rwa[P.reflectionPerm_self]⟩⟩,
  card_insert_of_notMem fun t=>by
   rcases mem_image.mp t with ⟨j,y,e⟩
   exact(Fc b s.1).mpr ((show j=I6 P s.1 from P.reflectionPerm_self s.1 j▸LS (
    P.reflectionPerm s.1) e)▸(FH y).1) (D s),
  card_image_of_injective _ (P.reflectionPerm s.1).injective]
private theorem KR [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b :
 P.Base) (u : P.weylGroup) (s : b.support) (h : ¬b.IsPos (u.1.indexEquiv s.1)) : weylLength b u =
 weylLength b (u * ofIdx P s.1) + 1:=by
 simpa[G7] using KS b _ s (Fv b h)
private theorem Hx (b : P.Base) (J : Finset b.support) {w : P.weylGroup}
 (hw : ∀ j ∈ J, b.IsPos (w.1.indexEquiv j.1)) {i : ι} (hi : b.IsPos i) (hsupp : ∀ j : b.support, j
 ∉ J → b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) j = 0) : b.IsPos (w.1.indexEquiv i):=by
 classical
 have h:P.rootSpanMem ℤ (w.1.indexEquiv i)=∑ s:b.support,b.toWeightBasisInt.repr (P.rootSpanMem ℤ
  i) s•P.rootSpanMem ℤ (w.1.indexEquiv s.1):=LD (by
   have g:P.root i=∑ s:b.support,b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) s•P.root s.1:= by
    simpa using LS Subtype.val (b.toWeightBasisInt.sum_repr (P.rootSpanMem ℤ i)).symm
   simp only[AddSubmonoidClass.coe_finsetSum,val_smul]
   rw[← Hom.root_weightMap_apply,g,MA];simp[map_zsmul,Hom.root_weightMap_apply])
 refine(GZ b _).mpr fun t=> ?_
 rw[h,MA,finsetSum_apply];refine sum_nonneg fun s _=> ?_
 simp only[map_zsmul,Finsupp.coe_smul,Pi.smul_apply,MD];by_cases e:s∈J
 · exact mul_nonneg ((GZ b i).mp hi s) ((GZ b _).mp (hw s e) t)
 · rw[hsupp s e,zero_mul]
private theorem F6 [Fintype ι] (b : P.Base) {u : P.weylGroup}
 (hpos : 0 < weylLength b u) : ∃ s : b.support, ¬b.IsPos (u.1.indexEquiv s.1):=by
 classical
 rcases card_pos.mp hpos with ⟨i,q⟩;rcases (FH q) with ⟨g,n⟩
 by_contra h;exact n (Hx b univ (fun s _=>Classical.not_not.mp fun e=>h ⟨s,
  e⟩) g fun _ o=>(o (mem_univ _)).elim)
private def AF [Fintype ι] (b : P.Base) (u : P.weylGroup) : Finset ι :=
 let _:DecidablePred b.IsPos:=Classical.decPred b.IsPos
 univ.filter fun β:ι=>b.IsPos β∧weylLength b (u*ofIdx P β)+1=weylLength b u
private def KD [Fintype ι] (b : P.Base) (χ : Dual ℚ N) :
 End ℚ (P.weylGroup→₀ℚ):=
 let _:DecidableEq P.weylGroup:=Classical.decEq P.weylGroup
 linearCombination ℚ fun u:P.weylGroup=>
  (AF b u).sum fun β:ι=>χ (P.coroot β)•single (u*ofIdx P β) (1:ℚ)
private def KE [Fintype ι] (b : P.Base) :
 Dual ℚ N →ₗ[ℚ] End ℚ (P.weylGroup →₀ ℚ) where
 toFun := KD b
 map_add' _ _ := by
  classical
  apply lhom_ext'; intro; ext; simp [KD, add_smul, M7]
 map_smul' _ _ := by
  classical
  apply lhom_ext'; intro; ext; simp [KD, mul_smul, M8]
private def IF (P : RootPairing ι ℚ M N) (s : ι) (χ : Dual ℚ N) : Dual ℚ N:=χ -
 χ (P.coroot s)•P.root' s
private theorem IG (s β : ι) (χ : Dual ℚ N) : IF P s χ (P.coroot β) = χ
 (P.coroot (P.reflectionPerm s β)):=by rw[← P.reflectionPerm_coroot s β];simp[IF,MJ]
private theorem Gx (s : ι) (e : Dual ℚ N) : IF P s e (P.coroot s) = -e (P.coroot
 s):=by
 simp only[IF,M4,LN,MD,P.root_coroot_eq_pairing,
  P.pairing_same];ring
private theorem IH (s : ι) (χ : Dual ℚ N) : IF P s (IF P s χ) = χ:=by
 ext;simp only[IF,M4,LN,MD,
  P.root_coroot_eq_pairing,P.pairing_same];ring
private def IJ (b : P.Base) (s : b.support) :
 End ℚ (P.weylGroup→₀ℚ):=
 let _:DecidableEq P.weylGroup:=Classical.decEq P.weylGroup
 let _:DecidablePred b.IsPos:=Classical.decPred b.IsPos
 linearCombination ℚ fun u:P.weylGroup=>
  if b.IsPos (u.1.indexEquiv s.1) then single (u*ofIdx P s.1) (1:ℚ) else 0
private theorem Fm {α : Type} {f g : (α →₀ ℚ) →ₗ[ℚ] (α →₀ ℚ)} (h : ∀ u, f (single u 1) = g
 (single u 1)) (x : α →₀ ℚ) : f x = g x:=LI (lhom_ext' fun u=>ext_ring (h
 u)) x
private theorem Fn [Fintype ι] (b : P.Base) (e : Dual ℚ N) (u : P.weylGroup) : KD b
 e (single u 1) = (AF b u).sum fun β => e (P.coroot β) • single (u * ofIdx P β) (1 : ℚ):=by
 unfold KD;rw[M5,MF]
private theorem GI (b : P.Base) (s : b.support) (u : P.weylGroup) [DecidablePred b.IsPos] :
 IJ b s (single u 1) = if b.IsPos (u.1.indexEquiv s.1) then single (u * ofIdx P s.1) 1
 else 0:=by unfold IJ;rw[M5,MF];split_ifs<;>rfl
private theorem Gy (b : P.Base) {s : b.support} {u : P.weylGroup} (h : ¬b.IsPos (u.1.indexEquiv
 s.1)) : IJ b s (single (u * ofIdx P s.1) 1) = single u 1:=by
 classical
 rw[GI,LM (Fv b h),G7]
private theorem IK (b : P.Base) (s : b.support) (y : P.weylGroup →₀ ℚ) :
 IJ b s (IJ b s y) = 0:=by
 classical
 refine Fm (f:=IJ b s ∘ₗ IJ b s) (g:=0) (fun z=> ?_) y
 simp only[LinearMap.comp_apply,LinearMap.zero_apply,GI];split_ifs with hz
 · rw[GI,LO];intro h
   exact(Fc b _).mpr ((KX z s.1:(z*ofIdx P s.1).1.indexEquiv s.1=_)▸h) hz
 · exact map_zero _
private def KU (b : P.Base) (L : List b.support) : P.weylGroup:=(L.map fun
 t:b.support=>ofIdx P t.1).prod
private theorem KW (b : P.Base) (M : List b.support) (t : b.support) : KU b (M ++
 [t]) = KU b M * ofIdx P t.1:=by simp[KU]
private theorem KT [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b :
 P.Base) (w₀ : P.weylGroup) (L : List b.support) : weylLength b (w₀ * KU b L) ≤ weylLength b
 w₀ + L.length:=by
 induction L using List.reverseRecOn with
 | nil => simp[KU]
 | append_singleton L t ih =>
  rw[KW,← MI,List.length_append,List.length_singleton]
  by_cases h:b.IsPos ((w₀*KU b L).1.indexEquiv t.1)
  · have :=KS b _ t h;omega
  · have :=KR b _ t h;omega
private theorem F7 [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b :
 P.Base) (w : P.weylGroup) : ∃ (w₀ : P.weylGroup) (L : List b.support), weylLength b w₀ = 0 ∧
 L.length = weylLength b w∧w₀ * KU b L = w:=by
 generalize hk:weylLength b w=k;induction k generalizing w with
 | zero => exact⟨w,[],hk,rfl,mul_one w⟩
 | succ k e =>
  rcases F6 b (u:=w) (by omega) with ⟨t,g⟩
  have q:=KR b w t g
  rcases e (w*ofIdx P t.1) (by omega) with ⟨w₀,L,o,n,h⟩
  exact⟨w₀,L ++ [t],o,by simp[n],by rw[KW,← MI,h,G7]⟩
private theorem KV [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {w₀
 : P.weylGroup} (hw₀ : weylLength b w₀ = 0) (L : List b.support) {γ : ι} (hγp : b.IsPos γ) (hn :
 ¬b.IsPos ((w₀ * KU b L).1.indexEquiv γ)) : ∃ L' : List b.support, L'.length + 1 = L.length∧
 w₀ * KU b L * ofIdx P γ = w₀ * KU b L':=by
 induction L using List.reverseRecOn generalizing γ with
 | nil =>
  simp only[KU,List.map_nil,List.prod_nil,MK] at hn
  classical
  exact absurd hw₀ (card_pos.mpr ⟨γ,mem_filter.mpr ⟨mem_univ _,hγp,hn⟩⟩).ne'
 | append_singleton M t ih =>
  rw[KW,← MI] at hn ⊢;by_cases e:γ=t.1
  · exact⟨M,by simp,e▸G7 _ _⟩
  · rcases ih (Gh b t hγp e) hn with ⟨n,g,h⟩;refine⟨n ++ [t],by simp[g],?_⟩
    rw[KW,← mul_assoc,← h,mul_assoc (w₀*KU b M),show ofIdx P t.1*ofIdx P γ=ofIdx P
     (P.reflectionPerm t.1 γ)*ofIdx P t.1 by rw[← KO,G7],← mul_assoc]
private theorem AG [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b :
 P.Base) {u : P.weylGroup} {s : b.support} (hu : b.IsPos (u.1.indexEquiv s.1)) {β : ι} (hβp :
 b.IsPos β) (hβs : β ≠ s.1) (hβl : weylLength b (u * ofIdx P s.1 * ofIdx P β) +
 1 = weylLength b (u * ofIdx P s.1)) : ¬b.IsPos ((u * ofIdx P s.1 *
 ofIdx P β).1.indexEquiv s.1):=by
 let S:=KS b;have F:=S u s hu;set v:=u*ofIdx P s.1
 have t: ¬b.IsPos (v.1.indexEquiv β):=fun D=>by
  rcases F7 b (v*ofIdx P β) with ⟨e,K,g,Q,o⟩
  rcases KV b g K hβp (fun h=>
   (Fc b _).mpr (KX v β▸by rwa[o] at h) D)
   with ⟨E,J,q⟩
  have :=KT b e E;rw[← q,o,G7,g] at this;omega
 rcases F7 b u with ⟨e,L,g,O,n⟩
 rcases KV b g L (Gh b s hβp hβs) (n.symm▸t) with ⟨y,H,q⟩;intro r
 have :=S (v*ofIdx P β) s r;have :=KT b e y
 rw[show e*KU b y=v*ofIdx P β*ofIdx P s.1 by
  simp only[← q,n,← KO,v,MI],g] at this;omega
private theorem KL [Fintype ι] [P.IsCrystallographic] [P.IsReduced]
 (b : P.Base) (s : b.support) (χ : Dual ℚ N) {u : P.weylGroup}
 (hu : b.IsPos (u.1.indexEquiv s.1)) :
 let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
 KD b χ (single (u * ofIdx P s.1) (1 : ℚ)) =
  IJ b s (KD b (IF P s.1 χ) (single u (1 : ℚ))) +
   χ (P.coroot s.1) • single u (1 : ℚ) := by
 classical
 intro _;set n:=u*ofIdx P s.1;let H:=Hy b;let F:=KS b
 have q:=F u s hu;have D:s.1∈AF b n:=mem_filter.mpr ⟨mem_univ _,H s,by rw[G7,q]⟩
 have r:∀ g,n*ofIdx P (P.reflectionPerm s.1 g)=u*ofIdx P g*ofIdx P s.1:=fun g=>by
  rw[← KO,← MI,← MI,G7]
 rw[Fn,← Finset.add_sum_erase _ _ D,MP,G7];congr 1
 rw[Fn,map_sum,show (AF b n).erase s.1=((AF b u).filter fun g=>b.IsPos ((u*ofIdx
  P g).1.indexEquiv s.1)).image (P.reflectionPerm s.1) from Finset.ext fun o=>by
  simp only[mem_erase,mem_image,mem_filter,AF,mem_univ,true_and]
  refine⟨fun ⟨hs,hp,hβ⟩=> ?_,fun ⟨g,⟨⟨hp,hγ⟩,hs⟩,e⟩=>e▸ ?_⟩
  · have y:u*ofIdx P (P.reflectionPerm s.1 o)=n*ofIdx P o*ofIdx P s.1:= by
     simp only[n,← KO,MI]
    have t:=AG b hu hp hs hβ
    have E:weylLength b (n*ofIdx P o)=_ :=KR b _ s t
    rw[← y] at E;have :=hβ.trans q;exact⟨_,⟨⟨Gh b s hp hs,by omega⟩,y.symm▸Fv b t⟩,
     P.reflectionPerm_self s.1 o⟩
  · refine⟨fun c=>(Fc b s.1).mpr ((show g=I6 P s.1 from P.reflectionPerm_self s.1 g▸LS
     (P.reflectionPerm s.1) c)▸hp) (H s),
     Gh b s hp fun c=>by rw[c,q] at hγ;omega,?_⟩
    rw[r,F _ s hs,hγ,q],
  Finset.sum_image fun _ _ _ _ h=>(P.reflectionPerm s.1).injective h,sum_filter]
 refine HU fun g _=> ?_
 rw[M9,GI];split_ifs with h
 · rw[IG,r]
 · exact(smul_zero _).symm
private theorem KK [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
 (s : b.support) (χ : Dual ℚ N) (x : P.weylGroup →₀ ℚ) : KD b χ (IJ b s x)
 = IJ b s (KD b (IF P s.1 χ) x) + χ (P.coroot s.1) • x:=by
 classical
 refine Fm (f:=KD b χ ∘ₗ IJ b s) (g:=IJ b s ∘ₗ KD b (IF
  P s.1 χ)+χ (P.coroot s.1)•1) (fun u=> ?_) x
 simp only[LinearMap.comp_apply,LinearMap.add_apply,LN,End.one_apply,GI]
 by_cases e:b.IsPos (u.1.indexEquiv s.1)
 · rw[LM e];exact KL b s χ e
 · rw[LO e,map_zero]
   have h:KD b _ _=_ :=KL b s (IF P s.1 χ) (Fv b e)
   rw[IH,G7] at h
   rw[h,MB,IK,MR,M9,Gy b e,Gx,neg_smul,neg_add_cancel]
private theorem HK [Fintype ι] (b : P.Base) (g : Dual ℚ N) {u : P.weylGroup} (h :
 weylLength b u = 0) : KD b g (single u 1) = 0:=by
 classical
 rw[Fn];exact sum_eq_zero fun n e=>absurd (mem_filter.mp e).2.2 (by omega)
private theorem KF [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (χ₁ χ₂
 : Dual ℚ N) : Commute (KD b χ₁) (KD b χ₂):=by
 classical
 refine LinearMap.ext (Fm (f:=KD b χ₁*KD b χ₂) (g:=KD b χ₂*KD b χ₁)
  fun u=> ?_)
 generalize hk:weylLength b u=k;induction k generalizing u χ₁ χ₂ with
 | zero => simp[End.mul_apply,HK b _ hk]
 | succ k q =>
  rcases F6 b (u:=u) (by omega) with ⟨s,n⟩
  have t:=KR b u s n;set v:=u*ofIdx P s.1
  have o:∀ h e:Dual ℚ N,(KD b h*KD b e) (single u 1)=IJ b s ((
   KD b (IF P s.1 h)*KD b (IF P s.1 e)) (single v 1))+h (P.coroot
   s.1)•KD b e (single v 1)+e (P.coroot s.1)•KD b h (single v 1)-(h (P.coroot s.1)*e
   (P.coroot s.1))•KD b (P.root' s.1) (single v 1):=fun h e=>by
   change KD b h (KD b e (single u 1))=_
   rw[← Gy b n,KK,MB,KK,M9]
   have :KD b (IF P s.1 e)=KD b e-e (P.coroot s.1)•KD b (P.root' s.1):= by
    change KE b _=_;rw[IF,map_sub,M9];rfl
   simp only[M3,this,M4,LN,smul_sub,MC,
    v];abel
  have r:=q (χ₁:=IF P s.1 χ₁) (χ₂:=IF P s.1 χ₂) (u:=v) (by omega)
  rw[o,o,r,mul_comm (χ₁ _)];abel
private def K3 {α : Type*} : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℚ):=mapRange.linearMap (
 Int.castAddHom ℚ).toIntLinearMap
private theorem K5 {α : Type*} : Injective (K3 (α := α)):=
 fun _ _ h=>Finsupp.ext fun w=>Int.cast_injective (LI h w)
private theorem K6 {α : Type*} (z : α) (m : ℤ) : K3 (single z m) = (m :
 ℚ) • single z (1 : ℚ):=by classical ext;simp[K3,single_apply]
private theorem K4 [Fintype ι] [P.IsCrystallographic] (b : P.Base) (a : ι)
 (x : P.weylGroup →₀ ℤ) : K3 (chevalleyCap b a x) = KD b (P.root' a) (K3
 x):=by
 classical
 refine LI (f:=K3 ∘ₗ chevalleyCap b a) (g:=(KD b (P.root'
  a)).restrictScalars ℤ ∘ₗ K3) (lhom_ext' fun u=>ext_ring ?_) x
 change K3 (chevalleyCap b a (single u 1))=KD b (P.root' a) (K3 (single
  u 1))
 rw[K6,Int.cast_one,MF,Fn]
 unfold chevalleyCap AF;rw[M5,MF,MA];exact HU fun e _=>by
  rw[map_zsmul,K6,Int.cast_one,MF,← Int.cast_smul_eq_zsmul ℚ]
  exact LS (· •_) (P.algebraMap_pairingIn ℤ a e)
/-- Any two Chevalley first-Chern-class operators `c_1(L_{-alpha_a})` and `c_1(L_{-alpha_c})` on
the Schubert homology `P.weylGroup ->_0 Z` commute. -/
theorem chevalleyCap_comm [Fintype ι] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (a c : ι) :
    Commute (chevalleyCap b a) (chevalleyCap b c) :=
  LinearMap.ext fun x => K5 (by
    simp only [Module.End.mul_apply, K4]
    exact DFunLike.congr_fun (KF b (P.root' a) (P.root' c)) (K3 x))
/-- Order independence of the cominuscule Mather class `matherClass b p w` under arbitrary
permutations of the positive inversion set `I(w)`. -/
theorem matherClass_eq_of_perm [Fintype ι] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (p : b.support) (w : P.weylGroup) (L : List ι)
    (hL : L.Perm (inversionSet b w).toList) :
    let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
    parabolicPush b p (chernListCap b L (Finsupp.single w (1 : ℤ))) = matherClass b p w := by
  intro _; unfold matherClass chernListCap
  have hlc : LeftCommutative (fun a acc => acc + chevalleyCap b a acc) :=
    ⟨fun a₁ a₂ acc => by
      simp only [MB, show chevalleyCap b a₁ (chevalleyCap b a₂ acc) =
        chevalleyCap b a₂ (chevalleyCap b a₁ acc) from
        LI (chevalleyCap_comm b a₁ a₂) acc]; abel1⟩
  exact LS (parabolicPush b p) (@List.Perm.foldr_eq _ _ _ _ _ hlc hL _)
private theorem KG [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
 (χ₁ χ₂ : Dual ℚ N) (m₁ m₂ : ℕ) : Commute ((KD b χ₁)^m₁) ((KD b χ₂)^m₂):=(
 KF b χ₁ χ₂).pow_pow m₁ m₂
private theorem KI [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b :
 P.Base) (s : b.support) (χ : Dual ℚ N) (m : ℕ) (x : P.weylGroup →₀ ℚ) : ((KD b χ)^m)
 (IJ b s x) = IJ b s (((KD b (IF P s.1 χ))^m) x) + χ (P.coroot
 s.1) • (range m).sum fun j => ((KD b χ)^j) (((KD b (IF P s.1 χ))^(m - 1 - j))
 x):=by
 induction m with
 | zero => simp
 | succ m e =>
  rw[pow_succ',End.mul_apply,e,map_add,KK,map_smul,map_sum,show (range
   m).sum (fun k=>KD b χ (((KD b χ)^k) (((KD b (IF P s.1 χ))^(m-1-k))
   x)))=(range m).sum fun k=>((KD b χ)^(k+1)) (((KD b (IF P s.1 χ))^(m-(k+1)))
   x) from
   HU fun k _=>by rw[show m-(k+1)=m-1-k by omega,MT];rfl]
  conv_rhs=>rw[sum_range_succ',MH]
  rw[show KD b (IF P s.1 χ) ((KD b (IF P s.1 χ)^m) x)=
   (KD b (IF P s.1 χ)^(m+1)) x by rw[MT];rfl]
  simp only[Nat.add_sub_cancel,Nat.sub_zero,MV,End.one_apply];abel
private theorem A9 [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b :
 P.Base) {t : ℕ} (f : Fin t → Dual ℚ N) (hinv : ∀ s : b.support, ∃ σ : Perm (Fin t), ∃
 ε : Fin t → ℤ, (∀ a, ε a = 1 ∨ ε a = -1)∧∀ a, IF P s.1 (f a) = (ε a : ℚ) • f (σ a)) {r : ℕ}
 (hr : 1 ≤ r) (x : P.weylGroup →₀ ℚ) : ∑ a : Fin t, ((KD b (f a))^(2 * r)) x = 0:=by
 classical
 let E:End ℚ (P.weylGroup→₀ℚ):=∑ a:Fin t,KD b (f a)^(2*r)
 rw[show (∑ a,(KD b (f a)^(2*r)) x)=E x from (LinearMap.sum_apply ..).symm]
 have V:∀ s y,E (IJ b s y)=IJ b s (E y):=fun s y=>by
  rcases hinv s with ⟨σ,ε,o,e⟩
  have J:∀ a,(ε a:ℚ)^2=1:=fun a=>by rcases o a with h | h<;>simp[h]
  have H:∀ a,(ε a:ℚ)^(2*r)=1:=fun a=>by rw[pow_mul,J,one_pow]
  have K:∀ a k,KD b (IF P s.1 (f a))^k=(ε a:ℚ)^k•KD b (f (σ a))^k:=fun a k=>by
   rw[show KD b (IF P s.1 (f a))=(ε a:ℚ)•KD b (f (σ a)) by
    change KE b _=_;rw[e a,M9];rfl,smul_pow]
  simp only[E,LinearMap.sum_apply,KI,M7,← MA]
  rw[show (∑ a,(KD b (IF P s.1 (f a))^(2*r)) y)=∑ a,(KD b (f a)^(2*r)) y by
   simp_rw[K,H,one_smul];exact Equiv.sum_comp σ fun a=>(KD b (f a)^(2*r)) y,
   add_eq_left]
  let T:Fin t→ℕ→P.weylGroup→₀ℚ:=fun a j=>(f a (P.coroot s.1)*(ε a:ℚ)^(2*r-1-j))•(KD b (f
   a)^j) ((KD b (f (σ a))^(2*r-1-j)) y)
  have hS:(∑ a,f a (P.coroot s.1)•(range (2*r)).sum fun j=>(KD b (f a)^j) ((KD b (
   IF P s.1 (f a))^(2*r-1-j)) y))=∑ a,(range (2*r)).sum (T a):=HU fun a _=>by
   rw[M8];exact HU fun j _=>by simp only[K,LN,M9,MC]
  rw[hS];set S:=∑ a,(range (2*r)).sum (T a);have D:S= -S:= by
   conv_lhs=>dsimp only[S];rw[← Equiv.sum_comp σ (fun a=>(range (2*r)).sum (T a))]
   dsimp only[S];rw[← Finset.sum_neg_distrib];refine HU fun a _=> ?_
   conv_lhs=>rw[← sum_range_reflect]
   rw[← Finset.sum_neg_distrib];refine HU fun j hj=> ?_
   have :=mem_range.mp hj;have Q:=LS (IF P s.1) (e a)
   have F:(ε (σ a):ℚ)^j•KD b (f (σ (σ a)))^j=(ε a:ℚ)^j•KD b (f a)^j:= by
    have hl:IF P s.1 ((ε a:ℚ)•f (σ a))=(ε a:ℚ)•IF P s.1 (f (σ a)):=
     LinearMap.ext fun _=>by simp[IF];ring
    rw[IH,hl,e (σ a)] at Q
    have O:=LS (fun φ:Dual ℚ N=>KE b φ^j) (LS ((ε a:ℚ)• ·) Q.symm)
    simp only[MC,← MI,← sq,J,ML,M9,smul_pow] at O;exact O
   have hc:f (σ a) (P.coroot s.1)= -(ε a:ℚ)*f a (P.coroot s.1):= by
    have :=LS (fun φ:Dual ℚ N=>φ (P.coroot s.1)) (e a);rw[Gx] at this
    rcases o a with h | h<;>simp[h] at this ⊢<;>linarith
   have Y:(ε a:ℚ)*(ε a:ℚ)^j=(ε a:ℚ)^(2*r-1-j):= by
    rcases o a with h | h
    · simp[h]
    · rw[h,Int.cast_neg,Int.cast_one,← MT,neg_one_pow_eq_pow_mod_two,
       neg_one_pow_eq_pow_mod_two (n:=2*r-1-j),
       show (j+1)%2=(2*r-1-j)%2 by omega]
   rw[show 2*r-1-(2*r-1-j)=j by omega,
    show (KD b (f (σ a))^(2*r-1-j)) ((KD b (f (σ (σ a)))^j) y)=(KD b (f (σ (σ
     a)))^j) ((KD b (f (σ a))^(2*r-1-j)) y) from LI (KG b _
     _ _ j) y,
    ← MC,← LN,F,hc]
   rw[LN,MC,show -(ε a:ℚ)*f a (P.coroot s.1)*(ε a:ℚ)^j=
    -(f a (P.coroot s.1)*((ε a:ℚ)*(ε a:ℚ)^j)) by ring,Y,neg_smul]
  exact Finsupp.ext fun w=>by have :S w= -(S w):=LI D w;change S w=0;linarith
 refine Fm (f:=E) (g:=0) (fun u=> ?_) x
 generalize hk:weylLength b u=k;induction k generalizing u with
 | zero =>
  simp only[E,LinearMap.sum_apply,LinearMap.zero_apply];refine sum_eq_zero fun a _=> ?_
  rw[show 2*r=(2*r-1)+1 by omega,pow_succ,M3,HK b _ hk,map_zero]
 | succ k U =>
  rcases F6 b (u:=u) (by omega) with ⟨s,q⟩
  have :=KR b u s q;have hi:=U (u:=u*ofIdx P s.1) (by omega)
  rw[← Gy b q,V,hi];exact map_zero _
private def A1 (b : P.Base) (J : Finset b.support) (u : P.weylGroup) : Prop:=∀ j∈J,b.IsPos (
 u.1.indexEquiv j.1)
private def I9 (b : P.Base) (J : Finset b.support) :
 End ℚ (P.weylGroup→₀ℚ):=
 let _:DecidableEq P.weylGroup:=Classical.decEq P.weylGroup
 let _:DecidablePred (A1 b J):=Classical.decPred (A1 b J)
 linearCombination ℚ fun u:P.weylGroup=>if A1 b J u then single u (1:ℚ) else 0
private theorem GJ (b : P.Base) (J : Finset b.support) (u : P.weylGroup) [DecidablePred (A1
 b J)] : I9 b J (single u 1) = if A1 b J u then single u 1 else 0:=by
 unfold I9;rw[M5,MF];split_ifs<;>rfl
private theorem IA (b : P.Base) {J : Finset b.support} {j : b.support} (hj
 : j ∈ J) (y : P.weylGroup →₀ ℚ) : I9 b J (IJ b j y) = 0:=by
 classical
 refine Fm (f:=I9 b J ∘ₗ IJ b j) (g:=0) (fun z=> ?_) y
 simp only[LinearMap.comp_apply,LinearMap.zero_apply,GI];split_ifs with hz
 · rw[GJ,LO fun h=>(Fc b _).mpr (KX z j.1▸h j hj) hz]
 · exact map_zero _
private theorem HL (b : P.Base) (J : Finset b.support) {f : End ℚ (P.weylGroup →₀ ℚ)} (q :
 ∀ j ∈ J, ∀ y, I9 b J (f (IJ b j y)) = 0) (x : P.weylGroup →₀ ℚ) : I9 b
 J (f x) = I9 b J (f (I9 b J x)):=by
 classical
 refine Fm (f:=I9 b J ∘ₗ f) (g:=I9 b J ∘ₗ f ∘ₗ I9 b J) (fun u=> ?_) x
 simp only[LinearMap.comp_apply,GJ];split_ifs with hu
 · rfl
 · obtain ⟨j,e,o⟩:∃ j∈J,¬b.IsPos (u.1.indexEquiv j.1):= by
    by_contra h;exact hu fun j e=>Classical.not_not.mp fun n=>h ⟨j,e,n⟩
   rw[map_zero,map_zero,← Gy b o,q j e]
private theorem IC [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
 (J : Finset b.support) (χ : Dual ℚ N) (hχ : ∀ j ∈ J, χ (P.coroot j.1) = 0) (x :
 P.weylGroup
 →₀ ℚ) : I9 b J (KD b χ x) = I9 b J (KD b χ (I9 b J x)):=
 HL b J (fun j hj y=>by
  rw[KK,hχ j hj,zero_smul,MQ,IA b hj]) x
private theorem HM [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {K₁ K₂ : List
 (Dual ℚ N)} (h : K₁.Perm K₂) (z : P.weylGroup →₀ ℚ) : K₁.foldr (fun χ a => a + KD b
 χ a) z = K₂.foldr (fun χ a => a + KD b χ a) z:=
 @List.Perm.foldr_eq _ _ _ _ _ ⟨fun φ ψ a=>by
  simp only[MB];rw[show KD b φ (KD b ψ a)=KD b ψ (KD b φ a) from
   LI (KF b φ ψ) a];abel⟩ h z
private theorem IB [Fintype ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
 (J : Finset b.support) (L : List (Dual ℚ N)) (hperm : ∀ j ∈ J, (L.map (IF P
 j.1)).Perm L) (x : P.weylGroup →₀ ℚ) : I9 b J (L.foldr (fun χ acc => acc + KD b χ
 acc) x) = I9 b J (L.foldr (fun χ acc => acc + KD b χ acc) (I9 b J x)):=by
 classical
 let F (K:List (Dual ℚ N)) z:=K.foldr (fun χ a=>a+KD b χ a) z
 have hE (K:List (Dual ℚ N)) z:F K z=(K.foldr (fun χ g=>(1+KD b χ) ∘ₗ g) (
  1:End ℚ _)) z:= by
  induction K with | nil=>rfl | cons _ _ i=>simp[F,i]
 change I9 b J (F L x)=I9 b J (F L _);simp only[hE L]
 refine HL b J (fun j t y=> ?_) x;rw[← hE L]
 suffices ∀ n K,K.length=n→(K.map (IF P j.1)).Perm K→F K (IJ b j y)=IJ
  b j (F K y) by
  rw[this _ L rfl (hperm j t),IA b t]
 intro n;induction n using Nat.strong_induction_on with | h n ih=>
 rintro (_ | ⟨χ,K⟩) rfl hp
 · rfl
 · by_cases q:IF P j.1 χ=χ
   · have E:χ (P.coroot j.1)=0:= by have :=LS (· (P.coroot j.1)) q;rw[Gx] at this;linarith
     rw[List.map_cons,q] at hp
     simp[F,ih _ (Nat.lt_succ_self _) K rfl hp.cons_inv,KK,q,E]
   · set e:=IF P j.1 χ
     have s:e∈K:=List.mem_of_ne_of_mem q (hp.subset (List.mem_cons_self ..))
     have r:(χ :: K).Perm (χ :: e :: K.erase e):=(List.perm_cons_erase s).cons χ
     have o:=(r.symm.map _).trans (hp.trans r);simp only[List.map_cons,IH,e] at o
     have D:(K.erase e).length<(χ :: K).length:= by
      have :=List.length_pos_of_mem s;rw[List.length_erase_of_mem s,length_cons];omega
     simp only[F,HM b r,foldr_cons,ih _ D _ rfl ((List.Perm.swap e χ _).trans
      o).cons_inv.cons_inv,MB,KK,show IF P j.1 e=χ from IH
      j.1 χ,show e (P.coroot j.1)= -χ (P.coroot j.1) from Gx j.1 χ,neg_smul,map_neg,M9,show
      ∀ z,KD b χ (KD b e z)=KD b e (KD b χ z) from LI (
      KF b χ e)];dsimp[e];abel
private theorem KH [Fintype ι] (b : P.Base) (χ : Dual ℚ N) {m : ℕ}
 {x : P.weylGroup →₀ ℚ} (hx : ∀ u ∈ x.support, weylLength b u < m) : ((KD b χ)^m) x = 0:=by
 classical
 have o:∀ r u,weylLength b u<r→(KD b χ^r) (single u 1)=0:=fun r=>by
  induction r with
  | zero => intro _ h;omega
  | succ r n =>
   intro u g;rw[pow_succ,M3,Fn,MA];exact sum_eq_zero fun q e=>by
    rw[M9,n _ (by have :=(mem_filter.mp e).2.2;omega),MG]
 rw[← sum_single x,Finsupp.sum,MA];refine sum_eq_zero fun u g=> ?_
 rw[show single u (x u)=x u•single u 1 by simp,M9,o m u (hx u g),MG]
private def Ju [Fintype ι] (b : P.Base) (d : ℕ) (χ : Dual ℚ N) (x :
 P.weylGroup →₀ ℚ) : P.weylGroup →₀ ℚ:=(range (d+1)).sum fun m=>((-1:ℚ)^m)•((KD b χ)^m) x
private def AC [Fintype ι] (b : P.Base) (p : b.support) : Finset ι :=
 let _:DecidablePred b.IsPos:=Classical.decPred b.IsPos
 univ.filter fun i:ι=>b.IsPos i∧b.toWeightBasisInt.repr (P.rootSpanMem ℤ i) p=1
private theorem AD [Fintype ι] [P.IsCrystallographic] [P.IsReduced]
 (b : P.Base) {p : b.support} (hp : IsCominuscule b p) {w : P.weylGroup}
 (hw : IsMinCosetRep b p w) :
 let _ : DecidableEq P.weylGroup := Classical.decEq P.weylGroup
 let _ : DecidableEq b.support := Classical.decEq b.support
 let _ : DecidableEq ι := Classical.decEq ι
 let J : Finset b.support := univ.erase p
 let U : Finset ι := AC b p \ inversionSet b w
 let Tlist : List (Dual ℚ N) := (AC b p).toList.map P.root'
 K3 (matherClass b p w) =
  I9 b J (Tlist.foldr (fun χ acc => acc + KD b χ acc)
   (I9 b J ((U.toList.map P.root').foldr (Ju b (weylLength b w))
    (single w (1 : ℚ))))) := by
 classical
 intro _ _ _ J U T;have E:inversionSet b w⊆AC b p:=fun i t=>by
  rcases (FH t) with ⟨r,q⟩
  refine mem_filter.mpr ⟨mem_univ _,r,(hp i r).resolve_left fun h0=>q (Hx b
   J (fun j n=>hw j (ne_of_mem_erase n)) r fun j n=> ?_)⟩
  rwa[show j=p by by_contra h;exact n (mem_erase.mpr ⟨h,mem_univ j⟩)]
 have S:T.Perm ((inversionSet b w).toList.map P.root' ++ U.toList.map P.root'):= by
  rw[← List.map_append];refine List.Perm.map _ ((List.perm_ext_iff_of_nodup (nodup_toList _) (
   List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,fun _ H _ hc e=>(mem_sdiff.mp (
   mem_toList.mp (e▸hc))).2 (mem_toList.mp H)⟩)).mpr fun i=> ?_)
  simp only[List.mem_append,mem_toList,U,mem_sdiff]
  exact⟨fun h=>(Classical.em (i∈inversionSet b w)).elim .inl fun t=>.inr ⟨h,t⟩,fun h=>h.elim (@E
   i) And.left⟩
 have V:∀ j∈J,(T.map (IF P j.1)).Perm T:=fun j n=>by
  have D:=ne_of_mem_erase n
  have o:∀ i∈AC b p,P.reflectionPerm j.1 i∈AC b p:=fun i t=>by
   rcases (FH t) with ⟨r,q⟩
   refine mem_filter.mpr ⟨mem_univ _,Gh b j r fun c=> ?_,(H5 b j i p D.symm).trans q⟩
   rw[c,show P.rootSpanMem ℤ j.1=b.toWeightBasisInt j from LD (
    b.coe_toWeightBasisInt_apply j).symm,Module.Basis.repr_self,single_eq_of_ne D.symm] at q;
    norm_num at q
  have hm:T.map (IF P j.1)=((AC b p).toList.map (P.reflectionPerm j.1)).map P.root'
   := by
   simp only[T,List.map_map];refine List.map_congr_left fun i _=>LinearMap.ext fun y=> ?_
   change P.toLinearMap _ y-_=P.toLinearMap (P.root _) y;simp[← P.reflectionPerm_root]
  rw[hm];refine List.Perm.map _ ((List.perm_ext_iff_of_nodup ((nodup_toList _).map (
   P.reflectionPerm j.1).injective) (nodup_toList _)).mpr fun i=> ?_)
  simp only[List.mem_map,mem_toList]
  exact⟨fun ⟨a,H,e⟩=>e▸o a H,fun h=>⟨_,o i h,P.reflectionPerm_self j.1 i⟩⟩
 rw[← IB b J T V,HM b S,List.foldr_append]
 have O:∀ K:List (Dual ℚ N),K.foldr (fun χ a=>a+KD b χ a) (K.foldr (Ju b (
  weylLength b w)) (single w 1))=single w 1:=fun K=>by
  induction K with
  | nil => rfl
  | cons χ K F =>
   have hp:∀(M:List (Dual ℚ N)) y,M.foldr (fun s a=>a+KD b s a) (Ju b (
    weylLength b w) χ y)=Ju b (weylLength b w) χ (M.foldr (fun s a=>a+KD b s a)
    y):=fun M y=>by
    induction M with
    | nil => rfl
    | cons s M im =>
     dsimp only[foldr_cons];rw[im];unfold Ju
     simp only[MB,M7,MH,MA,M9];congr 1
     exact HU fun m _=>LS ((-1:ℚ)^m• ·) (LI ((KF b χ s).pow_left
      m) _).symm
   dsimp only[foldr_cons];rw[hp,F]
   unfold Ju;rw[MA];simp_rw[map_smul,← End.mul_apply,← MT]
   conv_lhs=>arg 1;rw[sum_range_succ']
   conv_lhs=>arg 2;rw[M6]
   rw[pow_zero,pow_zero,one_smul,End.one_apply,KH b χ fun u Y=>by
     rw[mem_singleton.mp (support_single_subset Y)];omega,
    smul_zero,add_zero,add_comm _ (single w 1),add_assoc,← sum_add_distrib,
    sum_eq_zero fun m _=>by rw[pow_succ (-1:ℚ),mul_neg_one,neg_smul,neg_add_cancel],
    add_zero]
 have o:∀(L:List ι) z,K3 (chernListCap b L z)=(L.map P.root').foldr (fun χ a=>a+KD
  b χ a) (K3 z):=fun L z=>by
  induction L with
  | nil => rfl
  | cons _ _ F => simp only[chernListCap,foldr_cons,List.map_cons,MB,
     K4,← F]
 have Q:∀ z,K3 (parabolicPush b p z)=I9 b J (K3 z):=
  fun z=>Finsupp.induction_linear z (by simp) (fun _ _ r q=>by simp[r,q]) fun u a=>by
   classical
   rw[K6,M9,GJ,parabolicPush,M5,M9];congr 1
   by_cases h:IsMinCosetRep b p u
   · rw[LM h,LM (show A1 b J u from fun j n=>h j (ne_of_mem_erase n)),
      K6,Int.cast_one,MF]
   · rw[LO h,LO (show ¬A1 b J u from fun g=>h fun j n=>g j (mem_erase.mpr ⟨n,mem_univ
      j⟩)),map_zero]
 rw[O];unfold matherClass;rw[Q,o,K6,Int.cast_one,MF]
private theorem KJ [Fintype ι] (b : P.Base) (χ : Dual ℚ N) (m r d :
 ℕ) {z : P.weylGroup →₀ ℚ} (hz : ∀ u ∈ z.support, weylLength b u + r ≤ d) : ∀ u ∈ (((KD b
 χ)^m) z).support, weylLength b u + (r + m) ≤ d:=by
 classical
 induction m with
 | zero => simpa using hz
 | succ m t =>
  intro u n;rw[MT,M3] at n;set e:=(KD b χ^m) z
  have q:(e.support.sum fun v=>e v•KD b χ (single v 1)) u≠0:= by
   convert mem_support_iff.1 n using 2
   conv_rhs=>rw[← sum_single e]
   simp only[Finsupp.sum,MA];exact HU fun v _=>by
    rw[← M9,smul_single,MD,MK]
  rw[finsetSum_apply] at q;rcases exists_ne_zero_of_sum_ne_zero q with ⟨v,y,o⟩
  simp only[Finsupp.coe_smul,Pi.smul_apply,MD,Fn,finsetSum_apply] at o
  rcases exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul o) with ⟨s,g,D⟩
  have E:v*ofIdx P s=u:= by by_contra h;simp[h] at D
  have :=(mem_filter.mp g).2.2;have :=t v y;subst E;omega
end GeneralTheory
section E7RootSystem
open Finset RootPairing weylGroup
open Finsupp (single single_apply support_single_subset support_nonempty_iff finsetSum_apply)
private inductive U (α : Type) : Type | l (x : α) | b (ev od : U α)
open U
private def U.z {α : Type} : U α → ℕ → α
 | .l x,_=>x
 | .b ev od,k=>cond (beq (k%2) 1) (od.z (k/2)) (ev.z (k/2))
private def W : ℕ → (ℕ → Bool) → Bool | 0, _ => true | n + 1, f => f n && W n f
private theorem A4 {f : ℕ → Bool} : ∀ {n : ℕ}, W n f = true → ∀ k < n, f k = true
 | 0,_,_,hk=>absurd hk (Nat.not_lt_zero _)
 | _+1,h,k,hk=>(Nat.lt_succ_iff_lt_or_eq.mp hk).elim
  (A4 (Bool.and_eq_true_iff.1 h).2 k) (· ▸(Bool.and_eq_true_iff.1 h).1)
private def A5 : ℕ → (ℕ → Bool) → Bool | 0, _ => false | n + 1, f => f n || A5 n f
private theorem A6 {f : ℕ → Bool} : ∀ {n : ℕ}, A5 n f = true → ∃ k, k < n∧f k = true
 | 0,h=>absurd h Bool.false_ne_true
 | n+1,h=>(or_eq_true_iff.1 h).elim (⟨n,Nat.lt_succ_self n,·⟩) fun r=>
  let ⟨k,hk,hf⟩:=A6 r;⟨k,Nat.lt_succ_of_lt hk,hf⟩
private theorem Gw {f : ℕ → Bool} {s : ℕ} (hf : f s = true) : ∀ {n}, s < n → A5 n f = true
 | 0,h=>absurd h (Nat.not_lt_zero _)
 | _+1,h=>or_eq_true_iff.2 <|
  (Nat.lt_succ_iff_lt_or_eq.mp h).elim (.inr∘Gw hf) fun e=>.inl (e▸hf)
private def LV : ℤ → ℤ → Bool
 | .ofNat a,.ofNat c=>beq a c | .negSucc a,.negSucc c=>beq a c | _,_=>false
private theorem LW (x y : ℤ) : LV x y = true↔x = y:=by cases x<;>cases y<;>simp[LV]
private theorem Hj {n} {p : ℕ → Bool} (h : W n p = true) {k} (hk : k < n) : p k = true:=
 A4 h k hk
private theorem Gl {m n} {p : ℕ → ℕ → Bool} (h : W m (fun a => W n (p a)) = true) {a c}
 (ha : a < m) (hc : c < n) : p a c = true:=A4 (A4 h a ha) c hc
private theorem Fj {a c} (h : LV a c = true) : a = c:=(LW a c).mp h
private theorem Gn {a c : ℕ} (h : a.ble c = true) : a ≤ c:=Nat.ble_eq.mp h
private theorem G3 {a c : ℕ} (h : a.beq c = true) : a = c:=Nat.beq_eq.mp h
private theorem LX (x : ℤ) : LV x x = true:=(LW x x).mpr rfl
private theorem I1 {a c : ℕ} (h : a ≠ c) : beq a c = false:=Bool.eq_false_iff.2 (
 h∘Nat.beq_eq.mp)
private def A7 : Bool → Bool → Bool | true, true => true | false, false => true | _, _ => false
private theorem A8 {a c : Bool} (h : A7 a c = true) : a = c:=by
 cases a<;>cases c<;>cases h<;>rfl
private def Gi : ℤ → Bool | .ofNat _ => true | .negSucc _ => false
private theorem Gf (x : ℤ) : Gi x = true↔0 ≤ x:=by cases x<;>simp[Gi]
private def Li (x y : ℤ) : Bool:=Gi (y-x-1)
private theorem Lj (x y : ℤ) : Li x y = true↔x < y:=by unfold Li;rw[Gf];omega
private def HP (f : ℕ → ℤ) : ℤ:=f 0+f 1+f 2+f 3+f 4+f 5+f 6
private theorem Gp (g : ℕ → ℤ) : ∑ s : Fin 7, g s.1 = HP g:=by
 rw[Fin.sum_univ_seven];simp[HP,MO]
private theorem H6 {n : ℕ} (t : U ℕ) (r : W n (fun a => W n fun c => !((t.z a).beq
 (t.z c)) || a.beq c) = true) (g : W n (fun m => beq ((t.z m % 8) + (((t.z m >>> 3) % 8)
 <<< 3) + (((t.z m >>> 6) % 8) <<< 6) + (((t.z m >>> 9) % 8) <<< 9) + (((t.z m >>> 12) % 8) <<< 12)
 + (((t.z m >>> 15) % 8) <<< 15) + (((t.z m >>> 18) % 8) <<< 18)) (t.z m)) = true) {a c : ℕ} (q : a
 < n) (o : c < n) (y : ∀ s : Fin 7, (t.z a >>> (3 * s.1)) % 8 = (t.z c >>> (3 * s.1)) % 8) : a =
 c:=by
 have e:t.z a=t.z c:= by
  have d:∀ k (h:k<7),(t.z a>>>(3*k))%8=(t.z c>>>(3*k))%8:=fun k h=>y ⟨k,h⟩
  have D:t.z a%8=t.z c%8:=d 0 (by omega)
  rw[← G3 (Hj g q),← G3 (Hj g o),D,d 1 (by omega),d 2 (by omega),d 3 (by omega),d 4 (by
   omega),d 5 (by omega),d 6 (by omega)]
 simpa[e] using Gl r q o
private def Go : U ℕ:=b (b (b (l 599124) (l 574098)) (b (l 598801) (l 1090706))) (b (b (l
 598690) (l 398482)) (l 596042))
private def Ap (a c : ℕ) : ℤ:=(((Go.z a>>>(3*c))%8:ℕ):ℤ)-2
private def Ao (a c : Fin 7) : ℤ:=Ap a.1 c.1
private def FQ (a c : ℕ) : ℤ:=((((b (b (b (l 2288261252) (l 5720584486)) (b (l 4576522502) (l
 3360886882))) (b (b (l 3432390884) (l 4574290116)) (l 6864781704)):U ℕ).z a>>>(5*c))%32:ℕ):ℤ)
private def HX (a c : Fin 7) : ℤ:=FQ a.1 c.1
private def GS : U ℕ:=b (b (b (b (b (b (l 1) (l 37960)) (b (l 4616) (l 42121))) (b (b (l
 36864) (l 5257)) (b (l 585) (l 304785)))) (b (b (b (l 4096) (l 300104)) (b (l 37440) (l 337033)))
 (b (b (l 65) (l 38025)) (b (l 5192) (l 342161))))) (b (b (b (b (l 64) (l 37449)) (b (l 577) (l
 304265))) (b (b (l 576) (l 300105)) (b (l 299528) (l 337553)))) (b (b (b (l 262144) (l 299593)) (b
 (l 4680) (l 42641))) (b (b (l 37376) (l 304201)) (b (l 4681) (l 342226)))))) (b (b (b (b (b (l 8)
 (l 299585)) (b (l 584) (l 336969))) (b (b (l 4608) (l 304200)) (b (l 299584) (l 341641)))) (b (b (
 b (l 32768) (l 42056)) (b (l 37384) (l 304777))) (b (b (l 299008) (l 336968)) (b (l 37441) (l
 342225))))) (b (b (b (b (l 512) (l 5193)) (b (l 299520) (l 42633))) (b (b (l 520) (l 42057)) (b (l
 37448) (l 341649)))) (b (b (b (l 294912) (l 37961)) (b (l 4673) (l 337545))) (b (b (l 4672) (l
 300169)) (l 299592)))))
private def L (k j : ℕ) : ℤ:=(((GS.z k>>>(3*j))%8:ℕ):ℤ)
private def d (i j : ℕ) : ℤ:=if i<63 then L i j else -L (i-63) j
private def p (i : Fin 126) (j : Fin 7) : ℤ:=d i.1 j.1
private def DP (i : Fin 126) (j : Fin 7) : ℚ:=(p i j:ℚ)
private def G8 (i : ℕ) : ℕ:=if i<63 then i+63 else i-63
private theorem HQ {k : ℕ} (hk : k < 63) : 0 < HP (L k):=(Lj _ _).mp (A4 (
 rfl:W 63 (fun m=>Li 0 (HP (L m)))=true) k hk)
private theorem Fh : Injective DP:=fun i₁ i₂ h=>by
 have hz:∀ j:Fin 7,d i₁.1 j.1=d i₂.1 j.1:=fun j=>Int.cast_injective (congrFun h j)
 have hs:∑ j:Fin 7,d i₁.1 j.1=∑ j:Fin 7,d i₂.1 j.1:=by simp[hz]
 unfold d at hz hs
 by_cases h₁:i₁.1<63<;>by_cases h₂:i₂.1<63<;>
  simp only[h₁,h₂,↓reduceIte,Finset.sum_neg_distrib,Gp,neg_inj] at hz hs
 · exact LB (H6 GS rfl rfl h₁ h₂ fun s=>ofNat.inj (hz s))
 · have:=HQ h₁;have:=HQ (k:=i₂.1-63) (by omega);omega
 · have:=HQ h₂;have:=HQ (k:=i₁.1-63) (by omega);omega
 · have:=H6 GS rfl rfl (show i₁.1-63<63 by omega) (show i₂.1-63<63 by omega)
    fun s=>ofNat.inj (hz s);exact LB (by omega)
private def HS : Fin 126 ↪ (Fin 7 → ℚ):=⟨DP,Fh⟩
private def DU (s : ℕ) (u : ℕ → ℤ) : ℤ:=HP (fun c=>Ap s c*u c)
private def FX (u v : Fin 7 → ℤ) : ℤ:=∑ a:Fin 7,u a*∑ c:Fin 7,Ao a c*v c
private def Aa : (Fin 7 → ℚ) →ₗ[ℚ] (Fin 7 → ℚ) →ₗ[ℚ] ℚ:=∑ a:Fin 7,∑ c:Fin 7,(LinearMap.proj (
 R:=ℚ) (φ:=fun _:Fin 7=>ℚ) a).smulRight ((Ao a c:ℚ)•LinearMap.proj (R:=ℚ) (φ:=fun _:Fin 7=>ℚ)
 c)
private theorem Ha (x y : Fin 7 → ℚ) : Aa x y = ∑ a : Fin 7, x a * ∑ c : Fin 7, (Ao a c
 : ℚ) * y c:=by simp[Aa,mul_sum]
private theorem FY (a c : Fin 7) : Ao a c = Ao c a:=Fj (A4 (A4 (
 rfl:W 7 (fun m=>W 7 (fun n=>LV (Ap m n) (Ap n m)))=true) a.1 a.2) c.1
 c.2)
private theorem FR (x y : Fin 7 → ℚ) : Aa x y = Aa y x:=by
 simp only[Ha,mul_sum];rw[sum_comm];exact HU fun c _=>HU fun a _=>by rw[FY a c];ring
private theorem Fe (u v : Fin 7 → ℤ) : Aa (fun j => (u j : ℚ)) (fun j => (v j : ℚ)) = (FX u
 v : ℚ):=by rw[Ha];unfold FX;push_cast;rfl
private theorem Ae (i j : Fin 126) : Aa (DP i) (DP j) = (FX (p i)
 (p j) : ℚ):=Fe _ _
private theorem Hf (a c : Fin 7) : ∑ k : Fin 7, Ao a k * HX k c = if a = c then 2 else 0:=
 by
 have g:W 7 (fun m=>W 7 (fun n=>LV (HP fun k=>Ap m k*FQ k n) (if m.beq n then 2
  else 0)))=true:=rfl
 exact(Gp fun k=>Ap a.1 k*FQ k c.1).trans
  ((Fj (Gl g a.2 c.2)).trans (if h:a=c then by simp[h]
  else by simp[h,I1 fun e=>h (LB e)]))
private theorem FI (a c : Fin 7) : HX a c = HX c a:=Fj (A4 (A4 (rfl:W 7
 (fun m=>W 7 (fun n=>LV (FQ m n) (FQ n m)))=true) a.1 a.2) c.1 c.2)
private def Ab (φ : Dual ℚ (Fin 7 → ℚ)) (k : Fin 7) : ℚ:=(2:ℚ)⁻¹*∑ c:Fin 7,(HX k
 c:ℚ)*φ (Pi.single c 1)
private theorem GK (x : Fin 7 → ℚ) : x = ∑ s : Fin 7, x s • Pi.single s (1 : ℚ):=
 funext fun _=>by simp[Pi.single_apply]
private theorem Ac (x : Fin 7 → ℚ) : Ab (Aa x) = x:=funext fun k=>by
 have hs:∀ c,Aa x (Pi.single c 1)=∑ a,x a*(Ao a c:ℚ):=fun c=>by
  simp[Ha,Pi.single_apply]
 unfold Ab;rw[show ∑ c,(HX k c:ℚ)*Aa x (Pi.single c 1)=∑ a,x a*((∑ c,Ao a c*HX
  c k:ℤ):ℚ) by
  simp_rw[hs,mul_sum];rw[sum_comm];exact sum_congr rfl fun a _=>by
   push_cast;rw[mul_sum];exact sum_congr rfl fun c _=>by rw[FI];ring]
 simp[Hf];ring
private theorem Fi (φ : Dual ℚ (Fin 7 → ℚ)) : Aa (Ab φ) = φ:=LinearMap.ext fun
 y=>by
 rw[GK y,MA,MA];refine HU fun c _=> ?_
 simp only[M9,MD,Ha,Ab,Pi.single_apply,mul_ite,MK,MM,
  sum_ite_eq',mem_univ,↓reduceIte];congr 1
 rw[show (∑ k:Fin 7,(2:ℚ)⁻¹*(∑ a,(HX k a:ℚ)*φ (Pi.single a 1))*Ao k c)=(2:ℚ)⁻¹*∑ a,φ (
  Pi.single a 1)*((∑ k,Ao c k*HX k a:ℤ):ℚ) by
  push_cast;simp_rw[mul_sum,sum_mul];rw[sum_comm]
  exact HU fun _ _=>HU fun k _=>by rw[FY k c];ring]
 simp[Hf];ring
private def FJ : U ℕ:=b (b (b (b (b (b (l 196671) (l 159301736337447)) (b (l 71093285389456) (l
 221563511822384))) (b (b (l 57313415267336) (l 177444510815272)) (b (l 106385853778193) (l
 239502527175352)))) (b (b (b (l 17885068067332) (l 141985510396458)) (b (l 110471969738141) (l
 230430480292404))) (b (b (l 53192133969410) (l 208095553377836)) (b (l 124252376731171) (l
 265960605834812))))) (b (b (b (b (l 8865371406604) (l 168165768728219)) (b (l 79789511969802) (l
 212905667303730))) (b (b (l 44328093272210) (l 172979351442724)) (b (l 93259364288922) (l
 257026803276730)))) (b (b (b (l 303707350729478) (l 150849540690079)) (b (l 97689358567326) (l
 248160640145846))) (b (b (l 83875896560270) (l 190810998740777)) (b (l 133116142783382) (l
 274825961512765)))))) (b (b (b (b (b (l 4432697778177) (l 128686148309785)) (b (l 75356847654168)
 (l 217098083965101))) (b (b (l 40064268879881) (l 164283659474094)) (b (l 88826687311777) (l
 252662040649145)))) (b (b (b (l 33124945838725) (l 181599885415083)) (b (l 114904646731541) (l
 226204490488885))) (b (b (l 35632967796365) (l 199333016983217)) (b (l 145933654774036) (l
 270393284697790))))) (b (b (b (b (l 13299773244803) (l 155281116500380)) (b (l 62230614134035) (l
 234862603459379))) (b (b (l 48760766087563) (l 203798168212901)) (b (l 137102671301154) (l
 261527664778427)))) (b (b (b (l 22199895442311) (l 185932159062944)) (b (l 102156382621455) (l
 243729035025719))) (b (b (l 66660608396055) (l 195142475225007)) (l 119820805115046)))))
private def DT (s i : ℕ) : ℕ:=if i<63 then (FJ.z i>>>(7*s))%128 else G8 ((FJ.z (
 i-63)>>>(7*s))%128)
private theorem Fy (s i : ℕ) (e : s < 7) (n : i < 126) : DT s i < 126:=by
 have g:W 7 (fun t=>W 63 (fun k=>ble (((FJ.z k>>>(7*t))%128)+1) 126))=true:=rfl
 unfold DT;split_ifs with h
 · exact Gn (Gl g e h)
 · have :=Gn (A4 (Hj g e) (i-63) (by omega))
   unfold G8;split_ifs<;>omega
private def HV (s : Fin 7) (i : Fin 126) : Fin 126:=⟨DT s.1 i.1,Fy s.1 i.1 s.2 i.2⟩
private theorem DZ (s q : Fin 7) : d s.1 q.1 = if q = s then 1 else 0:=by
 have g:W 7 (fun a=>W 7 (fun c=>LV (d a c) (if c.beq a then 1 else 0)))=true:=rfl
 rw[Fj (Gl g s.2 q.2)];by_cases h:q=s
 · subst h;simp
 · simp[h,I1 fun e=>h (LB e)]
private theorem CQ (s : Fin 7) (u : ℕ → ℤ) : FX (fun q => u q.1) (p
 ⟨s.1,
 by omega⟩) = DU s.1 u:=
 Int.cast_injective (α:=ℚ)<|by
  rw[← Fe,FR,Fe];congr 1
  simp[FX,p,DZ s,DU,← Gp,Ao]
private theorem DS (s : Fin 7) (j : Fin 126) : DP (HV s j) = DP j -
 Aa (DP j) (DP ⟨s.1, by omega⟩) • DP ⟨s.1, by omega⟩:=by
 have g:W 7 (fun t=>W 126 fun m=>W 7 fun q=>LV (d (DT t m) q) (
  d m q-if q.beq t then DU t (d m) else 0))=true:=rfl
 ext q;simp only[Pi.sub_apply,Pi.smul_apply,MD,Ae]
 change (d (DT s.1 j.1) q.1:ℚ)=d j.1 q.1-(FX (fun m=>d j.1 m.1)
  _ :ℚ)*d s.1 q.1
 rw[CQ s (d j.1),DZ s q,Fj (Hj (Gl g s.2 j.2) q.2)]
 by_cases h:q=s
 · subst h;simp
 · simp[h,I1 fun e=>h (LB e)]
private theorem Fp (i : Fin 126) : Aa (HS i) (HS i) = 2:=by
 change Aa (DP i) (DP i)=2;rw[Ae,show FX (p i) (p i)=2 by
   have o:W 63 (fun m=>LV (HP fun a=>L m a*DU a (L m)) 2)=true:=rfl
   have e:∀ k<63,FX (fun j=>L k j.1) (fun j=>L k j.1)=2:=fun k g=>by
    unfold FX Ao
    simp_rw[show ∀ a:Fin 7,(∑ c:Fin 7,Ap a.1 c.1*L k c.1)=DU a.1 (L k) from
     fun a=>Gp fun n=>Ap a.1 n*L k n]
    rw[Gp fun n=>L k n*DU n (L k)];exact Fj (Hj o g)
   by_cases h:i.1<63
   · unfold p d;simp only[LM h];exact e i.1 h
   · simpa only[p,d,LO h,FX,mul_neg,neg_mul,Finset.sum_neg_distrib,neg_neg] using e (
      i.1-63) (by omega)];norm_num
private theorem Gz {f : Fin 126 → Fin 126} {i : Fin 126} (hf : ∀ j, DP (f j) = DP j -
 Aa (DP j) (DP i) • DP i) : Function.Involutive f:=fun j=>Fh<|by
 have h2:Aa (DP i) (DP i)=2:=Fp i
 rw[hf,hf,map_sub,M9,M4,LN,h2,MD]
 ext;simp only[Pi.sub_apply,Pi.smul_apply,MD];ring
private def DR (s : Fin 7) : Perm (Fin 126):=⟨HV s,HV s,Gz (DS s),Gz
 (DS s)⟩
private def Ge : U ℕ:=b (b (b (b (b (b (l 0) (l 3813)) (b (l 3164) (l 4452))) (b (b (l 3621) (
 l 3354)) (b (l 1681) (l 6070)))) (b (b (b (l 3147) (l 4358)) (b (l 2685) (l 5525))) (b (b (l 514)
 (l 3909)) (b (l 3251) (l 7643))))) (b (b (b (b (l 1120) (l 2805)) (b (l 1123) (l 4998))) (b (b (l
 1555) (l 3902)) (b (l 4270) (l 6597)))) (b (b (b (l 5181) (l 3350)) (b (l 2700) (l 5529))) (b (b (
 l 3149) (l 4446)) (b (l 2244) (l 8680)))))) (b (b (b (b (b (l 3163) (l 2798)) (b (l 2129) (l
 4981))) (b (b (l 2588) (l 4910)) (b (l 3238) (l 6588)))) (b (b (b (l 4164) (l 4356)) (b (l 3717) (
 l 5534))) (b (b (l 4166) (l 5453)) (b (l 2237) (l 8162))))) (b (b (b (b (l 2130) (l 2803)) (b (l
 3702) (l 4995))) (b (b (l 2698) (l 3900)) (b (l 3253) (l 7124)))) (b (b (b (l 4654) (l 3357)) (b (
 l 1684) (l 6061))) (b (b (l 2132) (l 4454)) (l 3806)))))
private def GU (k : ℕ) : ℕ:=Ge.z k%8
private def GV (k : ℕ) : ℕ:=(Ge.z k>>>3)%64
private def Ga (k : ℕ) : ℕ:=Ge.z k>>>9
private def FN (s : ℕ) : Fin 7:=⟨s%7,mod_lt s (Nat.zero_lt_succ 6)⟩
private def FS : ℕ → ℕ → Perm (Fin 126)
 | 0,_=>DR 0
 | n+1,k=>if k=0 then DR 0 else (DR (FN (GU k))).trans
  ((FS n (GV k)).trans (DR (FN (GU k))))
private def FD (i : Fin 126) : Perm (Fin 126) :=
 let k:=if i.1<63 then i.1 else i.1-63;FS (Ga k) k
private theorem DN (i j : Fin 126) : HS (FD i j) = HS j - Aa (HS j) (HS i) •
 HS i:=by
 let J:=DS
 have F:W 63 (fun k=>k.beq 0 || ((GU k+1).ble 7&&(GV k+1).ble 63&&(Ga k).beq (Ga (GV
  k)+1)&&beq (DT (GU k) (GV k)) k))=true:=rfl
 have y:W 63 (fun k=>!((Ga k).beq 0) || k.beq 0)=true:=rfl
 have o:∀ n k (r:k<63),Ga k=n→∀ m,DP (FS n k m)=
  DP m-Aa (DP m) (DP ⟨k,by omega⟩)•DP ⟨k,by omega⟩:=fun n=>by
  induction n with
  | zero =>
   intro k r t m;obtain rfl:k=0:= by simpa[t] using Hj y r
   exact J 0 m
  | succ n E =>
   intro k r t m;have e:k≠0:= by rintro rfl;cases t
   have h:=Hj F r
   simp only[I1 e,Bool.false_or,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
   rcases h with ⟨⟨⟨D,o⟩,hdn⟩,hsp⟩;set s:Fin 7:=⟨GU k,D⟩;set g:Fin 126:=⟨s.1,by omega⟩
   unfold FS;rw[LO e,show FN (GU k)=s from LB (LQ D)]
   change DP (HV s (FS n _ (HV s m)))=_;rw[J,E _ o (by omega),J,
    show (⟨k,by omega⟩:Fin 126)=HV s ⟨GV k,by omega⟩ from LB hsp.symm,
    J]
   have H:Aa (DP g) (DP g)=2:=Fp g;simp only[map_sub,M9,M4,LN,MD]
   rw[H,show Aa (DP g) (DP ⟨GV k,by omega⟩)=_ from FR _ _]
   ext;simp only[Pi.sub_apply,Pi.smul_apply,MD];ring
 change DP _=DP j-Aa (DP j) (DP i)•DP i;unfold FD;split_ifs with hi
 · exact o _ i.1 hi rfl j
 · rw[o _ _ (by omega) rfl j,show DP i= -DP ⟨i.1-63,by omega⟩ from
    funext fun q=>by
     change (d i.1 q.1:ℚ)= -(d _ q.1:ℚ);simp[d,hi,show i.1-63<63 by omega],
    map_neg,smul_neg,neg_smul,neg_neg]
private def Fz (i : Fin 126) : Fin 126 ≃ Fin 126:=⟨FD i,FD i,Gz (DN i),Gz (
 DN i)⟩
private instance : Aa.IsPerfPair:=
 have h:Bijective Aa:=⟨Function.LeftInverse.injective Ac,fun φ=>⟨_,Fi
  φ⟩⟩
 ⟨h,by rwa[show Aa.flip=Aa from
  LinearMap.ext fun x=>LinearMap.ext fun y=>FR y x]⟩
private def I : RootPairing (Fin 126) ℚ (Fin 7 → ℚ) (Fin 7 → ℚ):=
 RootPairing.mk Aa HS HS Fp Fz (fun i j=>(DN i j).symm) (fun i j=>FR (HS
 i) (HS j)▸(DN i j).symm)
private def G (s : Fin 7) : Fin 126:=⟨s.1,Nat.lt_trans s.2 (Nat.lt_succ_of_le (
 Nat.le_add_left 7 118))⟩
private theorem DX (s : Fin 7) : I.root (G s) = Pi.single s
 (1 : ℚ):=funext fun q=>by
 change (d s.1 q.1:ℚ)=_;rw[DZ s q,Pi.single_apply];split_ifs<;>rfl
private theorem FK (s) : I.root (G s) = Pi.single s 1:=DX s
private theorem DY (a c : Fin 7) : I.toLinearMap (I.root
 (G a)) (I.coroot (G c)) = (Ao a c : ℚ):=by
 change Aa (I.root _) (I.root _)=_;simp[FK,Ha,Pi.single_apply]
private theorem GW : Submodule.span ℚ (Set.range I.root) = ⊤:=eq_top_iff.2 fun x
 _=>GK x▸Submodule.sum_mem _ fun s _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨G
 s,FK s⟩)
private instance e7IsRootSystem : I.IsRootSystem:=⟨GW,GW⟩
private instance e7IsCrystallographic : I.IsCrystallographic:=⟨fun i j=>⟨_,(Fe (
 p i) (p j)).symm⟩⟩
private instance e7IsReduced : I.IsReduced:=
 ⟨fun i j hn=>(Classical.em (i=j)).elim (.inl∘LS _) fun h=>.inr<|by
  rw[LinearIndependent.pair_iff' (I.ne_zero i)] at hn
  obtain ⟨c,hc⟩:∃ c:ℚ,c•I.root i=I.root j:=by
   by_contra n;exact hn fun c hc=>n ⟨c,hc⟩
  have g:Aa (HS i) (HS i)=2:=Fp i;have e:=Fp j
  change Aa (I.root j) (I.root j)=2 at e
  rw[← hc,M9,M9,LN,MD,MD] at e
  change c*(c*Aa (HS i) (HS i))=2 at e;rw[g] at e
  rcases mul_self_eq_one_iff.1 (show c*c=1 by linarith) with rfl | rfl
  · rw[MF] at hc;exact absurd (I.root.injective hc) h
  · rw[← hc,neg_one_smul,neg_neg]⟩
private instance e7IsIrreducible : I.IsIrreducible:=by
 have F:∀ q:Submodule ℚ (Fin 7→ℚ),(∀ i,q∈End.invtSubmodule (I.reflection i))→
  q≠⊥→q=⊤:=fun q r E=>by
  have e:∀ a c,Ao a c= -1→Pi.single a 1∈q→Pi.single c 1∈q:=fun a c U J=>by
   have h:I.reflection _ _∈q:=r (G c) (FK a▸J)
   rw[I.reflection_apply,show I.coroot' (G c) (I.root
    (G a))= -1 by
    change I.toLinearMap _ _=_;rw[DY,U];norm_num,
    FK a,FK c,neg_one_smul,sub_neg_eq_add] at h
   simpa using q.sub_mem h J
  obtain ⟨s,g⟩:∃ s:Fin 7,Pi.single s 1∈q:=by
   by_contra T
   refine E (eq_bot_iff.2 fun x o=> ?_)
   have V:Aa x=0:=LinearMap.ext fun y=>by
    rw[GK y,MA];refine sum_eq_zero fun s _=> ?_
    rw[M9,MD];refine mul_eq_zero.mpr (.inr ?_);by_contra S
    have H:=q.sub_mem o (show I.reflection _ x∈q from r (G s) o)
    rw[I.reflection_apply,sub_sub_cancel,FK] at H
    exact T ⟨s,(Submodule.smul_mem_iff q (by rwa[← FK s] at S)).mp H⟩
   exact (Ac x).symm.trans (by ext;simp[Ab,V])
  have D:Pi.single 3 1∈q:=by
   rcases s with ⟨_ | _ | _ | _ | _ | _ | _ | n,h⟩
   exacts[e 2 3 rfl (e 0 2 rfl g),e 1 3 rfl g,e 2 3 rfl g,g,e 4 3 rfl g,e 4 3 rfl (e 5 4 rfl g),e 4
    3 rfl (e 5 4 rfl (e 6 5 rfl g)),absurd h (by omega)]
  have Q:=e 3 2 rfl D;have O:=e 3 4 rfl D;have K:=e 4 5 rfl O
  exact eq_top_iff.2 fun x _=>GK x▸q.sum_mem fun ⟨t,ht⟩ _=>q.smul_mem _<|by
   rcases t with _ | _ | _ | _ | _ | _ | _ | t
   exacts[e 2 0 rfl Q,e 3 1 rfl D,Q,D,O,K,e 5 6 rfl K,absurd ht (by omega)]
 exact ⟨inferInstance,inferInstance,F,fun q r=>F q fun i x o=>by
  have h:I.coreflection i x∈q:=r i o
  rwa[show I.coreflection i x=I.reflection i x by
   rw[coreflection_apply,reflection_apply];congr 2;exact FR _ _] at h⟩
private def Hh : Finset (Fin 126):=univ.map ⟨G,fun _ _ h=>LB (LS (fun x:Fin
 126=>x.1) h)⟩
private theorem FF : LinearIndepOn ℚ I.root (Hh : Set (Fin 126)):=by
 rw[linearIndepOn_iff'];intro t g h D i q;rcases mem_map.mp (h q) with ⟨s,_,rfl⟩
 classical
 have e:=congrFun D s;simp only[Finset.sum_apply,Pi.smul_apply,MD,
  Pi.zero_apply,← add_sum_erase _ _ q] at e
 rw[show ∑ j∈t.erase _,g j*I.root j s=0 from sum_eq_zero fun j y=>by
  rcases mem_erase.mp y with ⟨n,o⟩;rcases mem_map.mp (h o) with ⟨r,_,rfl⟩
  change g _*I.root (G r) s=0
  rw[FK,Pi.single_eq_of_ne' (n∘LS G),MM],
  add_zero] at e
 change _*I.root (G s) s=0 at e;rw[FK] at e;simpa using e
private theorem FG (i : Fin 126) : I.root i ∈ AddSubmonoid.closure (I.root
 '' Hh) ∨ -I.root i ∈ AddSubmonoid.closure (I.root '' Hh):=by
 have e:∀ k<63,(fun q:Fin 7=>(L k q.1:ℚ))∈AddSubmonoid.closure (I.root '' Hh):=
  fun k _=>by
  rw[show (fun q:Fin 7=>(L k q.1:ℚ))=∑ s:Fin 7,((GS.z k>>>(3*s.1))%8)•I.root
   (G s) from
   funext fun q=>by simp[FK,Pi.single_apply];rfl]
  refine sum_mem fun s _=>nsmul_mem (AddSubmonoid.subset_closure ?_) _
  exact⟨G s,mem_map.mpr ⟨s,mem_univ s,rfl⟩,rfl⟩
 by_cases h:i.1<63
 · exact .inl (by convert e i.1 h using 1;ext q;exact LS Int.cast (LM h))
 · refine .inr (by
    convert e (i.1-63) (by omega) using 1;ext;change -(d _ _ :ℚ)=_
    simp[d,h])
private def Z : I.Base:=⟨Hh,FF,FF,FG,FG⟩
private def Da (s : Fin 7) : Z.support:=⟨G s,mem_map.mpr ⟨s,mem_univ s,rfl⟩⟩
private def v : Z.support:=Da 6
private theorem G9 (j : Z.support) : ∃ s, j = Da s :=
 let ⟨s,_,h⟩:=mem_map.mp j.2;⟨s,LD h.symm⟩
private theorem GC {a c : Fin 7} : Da a = Da c↔a = c:=⟨fun h=>LB (LS (fun
 x:Z.support=>x.1.1) h),LS Da⟩
private theorem Eh (i : Fin 126) (s : Fin 7) : Z.toWeightBasisInt.repr
 (I.rootSpanMem ℤ i) (Da s) = p i s:=by
 rw[show I.rootSpanMem ℤ i=∑ t,p i t•Z.toWeightBasisInt (Da t) from
  LD (funext fun q=>by
   simp[Base.coe_toWeightBasisInt_apply,Da,FK,Pi.single_apply];rfl),
  map_sum,finsetSum_apply]
 simp[Module.Basis.repr_self,single_apply,GC]
private theorem GO (i s) : Z.toWeightBasisInt.repr (I.rootSpanMem ℤ i) (Da
 s) = p i s:=Eh i s
private theorem EB (i : Fin 126) : Z.IsPos i↔i.1 < 63:=by
 rw[GZ];refine⟨fun h=> ?_,fun h j=> ?_⟩
 · by_contra g
   have e:0≤∑ s,p i s:=sum_nonneg fun s _=>GO i s▸h (Da s)
   simp only[p,d,LO g,Finset.sum_neg_distrib,Gp] at e
   have :=HQ (k:=i.1-63) (by omega);omega
 · rcases G9 j with ⟨s,rfl⟩;rw[GO,p,d,LM h];exact Int.natCast_nonneg _
private theorem Gb (i) : Z.IsPos i↔i.1 < 63:=EB i
private theorem Fq {i : Fin 126} {c : Fin 7} (h : 0 < p i c) : Z.IsPos i:=
 (Gb i).mpr<|by by_contra g;simp[p,d,g,L] at h;omega
private theorem FZ {k : ℕ} (e : k < 63) : Z.height ⟨k, by omega⟩ = HP (L k):=by
 let g:=Z.support
 rw[Ht];change ∑ j∈g.attach,_=_
 rw[show g.attach=univ.map ⟨Da,fun _ _=>GC.mp⟩ from
  Finset.ext fun j=>by simpa using let ⟨s,h⟩:=G9 j;⟨s,h.symm⟩,sum_map,← Gp]
 exact HU fun s _=>by
  change Z.toWeightBasisInt.repr _ (Da s)=_;rw[GO,p,d,LM e]
private theorem EA : IsCominuscule Z v:=fun i hi=>by
 have h:=A4 (rfl:W 63 (fun m=>LV (L m 6) 0||LV (L m 6) 1)=true) i.1 ((
  EB i).mp hi)
 simpa[v,Eh,p,d,(EB i).mp hi,LW] using h
private def DQ (s : Fin 7) : I.weylGroup:=ofIdx I
 (G s)
private theorem H0 (u : I.weylGroup) (i : Fin 126) : u.1.indexEquiv (u⁻¹.1.indexEquiv
 i) = i:=by change (u*u⁻¹).1.indexEquiv i=i;simp
private theorem GF (u : I.weylGroup) (i : Fin 126) : u⁻¹.1.indexEquiv (u.1.indexEquiv
 i) = i:=by change (u⁻¹*u).1.indexEquiv i=i;simp
private theorem Hg (w : I.weylGroup) : weylLength Z w⁻¹ = weylLength Z w:=by
 classical
 refine card_bij (fun i _=>I6 I (w⁻¹.1.indexEquiv i)) (fun i g=>let ⟨p,n⟩:=(FH g);
  mem_filter.mpr ⟨mem_univ _,(Fc Z _).mp n,fun h=>(Fc Z i).mpr (H0 w i▸KX w
  _▸h) p⟩) (fun _ _ _ _ h=>w⁻¹.1.indexEquiv.injective (by
   simpa[I7] using LS (I6 I) h))
  fun j e=>let ⟨p,n⟩:=(FH e);⟨I6 I (w.1.indexEquiv j),mem_filter.mpr ⟨mem_univ _,(
   Fc Z _).mp n,fun h=>(Fc Z j).mpr (GF w j▸KX w⁻¹ _▸h) p⟩,
   by rw[KX,I7,GF]⟩
private theorem H7 (s : Fin 7) : (DQ s)⁻¹ = DQ s:=inv_eq_iff_mul_eq_one.mpr (
 KP _)
private theorem FT (s : Fin 7) (u : I.weylGroup) (h : ¬Z.IsPos (u⁻¹.1.indexEquiv
 (G s))) : weylLength Z u = weylLength Z (DQ s * u) + 1:=by
 let g:=Hg;have e:=KR Z u⁻¹ (Da s) h
 change _=weylLength Z (u⁻¹*DQ s)+1 at e
 rwa[show u⁻¹*DQ s=(DQ s*u)⁻¹ by rw[mul_inv_rev,H7],
  g,g] at e
private theorem FO {e : Fin 126} (n : Z.IsPos e) (o : Z.height e = 1) : ∃ s : Fin 7, e =
 G s:=by
 have g:=(Gb e).mp n
 have h:=A4 (rfl:W 63 (fun m=>!(LV (HP (L m)) 1) || (m+1).ble 7)=true) e.1 g
 rw[← (FZ g).symm.trans o] at h;exact⟨⟨e.1,by simpa[LX] using h⟩,rfl⟩
private theorem G1 (u : I.weylGroup) (i : Fin 126) : u.1.weightMap
 (I.root i) = I.root (u.1.indexEquiv i):=Hom.root_weightMap_apply
 I I i u.1.toHom
private theorem GM (u : I.weylGroup) (i : Fin 126) : u⁻¹.1.toHom.coweightMap
 (I.coroot i) = I.coroot (u.1.indexEquiv i):=Hom.coroot_coweightMap_apply
 I I i u⁻¹.1.toHom
private theorem GN (u : I.weylGroup) (x y : Fin 7 → ℚ) : Aa (u.1.weightMap x)
 (u⁻¹.1.toHom.coweightMap y) = Aa x y:=by
 have h:=LI (Hom.weight_coweight_transpose_apply I I (
  u⁻¹.1.toHom.coweightMap y) u.1.toHom) x
 exact h.trans (LS (Aa x) (by change (u⁻¹*u).1.toHom.coweightMap y=y;simp))
private theorem Gq {u v : I.weylGroup} (h : ∀ s, u.1.indexEquiv (G s) =
 v.1.indexEquiv (G s)) : u = v:=by
 apply LD;apply Equiv.weightHom_injective;ext x q
 change u.1.weightMap x q=v.1.weightMap x q;refine congrFun ?_ q;conv_lhs=>rw[GK x]
 conv_rhs=>rw[GK x]
 simp only[← FK,MA,M9,G1,h]
private theorem H8 (k : ℕ) (hk : k < 63) : I.root ⟨k, by omega⟩ = ∑ t : Fin 7,
 L k t.1 • I.root (G t):=funext fun q=>by
 simp only[Finset.sum_apply,Pi.smul_apply,FK,← Int.cast_smul_eq_zsmul ℚ,MD,
  Pi.single_apply,mul_ite,MK,MM,sum_ite_eq,mem_univ,↓reduceIte]
 exact LS (Int.cast (R:=ℚ)) (LM hk:d k q.1=_)
private theorem E2 {u : I.weylGroup} (hu : weylLength Z u =
 0) : u = 1:=by
 classical
 let S:=Hy Z;let T:=DY
 have D:∀ w:I.weylGroup,weylLength Z w=0→∀ i,Z.IsPos i→ Z.IsPos (
  w.1.indexEquiv i):=fun w E i J=>by
  by_contra F;exact absurd E (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,J,F⟩⟩).ne'
 have H:∀ s,∃ t,u.1.indexEquiv (G s)=G t:=fun s=>by
  set j:=u.1.indexEquiv (G s);have h:=D u hu _ (S (Da s));have o:=(Gb j).mp h
  refine FO h (le_antisymm ?_ h)
  have r:Z.height (G s)=1:=(FZ (by omega)).trans<|Fj (A4 (rfl:W 7 (
   fun m=>LV (HP (L m)) 1)=true) s.1 s.2)
  have q:I.rootSpanMem ℤ (G s)=∑ t,L j.1 t.1•I.rootSpanMem
   ℤ (u⁻¹.1.indexEquiv (G t)):=LD (by
    simp only[AddSubmonoidClass.coe_finsetSum,val_smul,← G1 u⁻¹,← map_zsmul,← MA,←
     H8 j.1 o]
    rw[G1,GF])
  rw[← r,show Z.height j=∑ t:Fin 7,L j.1 t.1 from (FZ o).trans (Gp _).symm,
   Ht Z (G s),q]
  simp_rw[map_sum,finsetSum_apply];rw[sum_comm];refine sum_le_sum fun t _=> ?_
  simp only[map_zsmul,Finsupp.coe_smul,Pi.smul_apply,MD,← mul_sum,← Ht]
  exact le_mul_of_one_le_right (Int.natCast_nonneg _) (D u⁻¹ ((Hg u).trans hu) _ (S (Da t)))
 choose σ hσ using H
 have g:Injective σ:=fun a c e=>LB<|LS (fun x:Fin 126=>x.1)<|
  u.1.indexEquiv.injective ((hσ a).trans ((LS G e).trans (hσ c).symm))
 let e:Perm (Fin 7):=ofBijective σ ⟨g,Finite.injective_iff_surjective.mp g⟩
 have K:∀ a c,Ao (e a) (e c)=Ao a c:=fun a c=>Gk<|by
  have :=GN u (I.root (G a)) (I.coroot (G c))
  change I.toLinearMap _ _=I.toLinearMap _ _ at this
  rwa[G1,GM,hσ,hσ,T,T] at this
 have O:∀ a,HX (e a) (e a)=HX a a:=fun a=>by
  have Q:2*HX (e a) (e a)=2*HX a a:=calc
   2*HX (e a) (e a)=∑ k,(∑ m,HX a m*Ao m k)*HX (e k) (e a):= by
    simp[show ∀ k,∑ m,HX a m*Ao m k=if a=k then 2 else 0 from fun k=>by
     simpa only[FI a,FY _ k,MJ,@eq_comm (Fin 7) k] using Hf k a]
   _=∑ m,HX a m*∑ k,Ao (e m) (e k)*HX (e k) (e a):= by
    simp_rw[sum_mul,mul_sum,K,MI];exact sum_comm
   _=2*HX a a:= by
    simp_rw[fun m=>Equiv.sum_comp e fun k=>Ao (e m) k*HX k (e a),Hf,e.apply_eq_iff_eq];
     simp[mul_ite];ring
  omega
 have y:W 7 (fun m=>W 7 (fun n=>!(LV (FQ m m) (FQ n n)) || m.beq n))=true:=rfl
 exact Gq fun s=>(hσ s).trans<|LS G<|LB<|by
  simpa[show FQ (σ s).1 (σ s).1=FQ s.1 s.1 from O s,LX] using A4 (A4 y (σ
   s).1 (σ s).2) s.1 s.2
private def Bz : Dual ℚ (Fin 7 → ℚ) :=
 { toFun := fun y => y 6, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
private def FV : Dual ℚ (Fin 7 → ℚ) :=
 { toFun := fun y => y 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
private theorem C0 (i : Fin 126) : Bz (I.coroot i) = (p i 6 : ℚ):=
 rfl
private theorem Ff : FV = I.root' 62:=LinearMap.ext fun y=>by
 have hb:W 7 (fun s=>LV (DU s (L 62)) (if s.beq 0 then 1 else 0))=true:=rfl
 rw[GK y,MA,MA];refine HU fun s _=> ?_
 rw[M9,M9];congr 1
 change (Pi.single s (1:ℚ):Fin 7→ℚ) 0=Aa (DP 62) (Pi.single s 1)
 rw[show Aa (DP 62) (Pi.single s 1)=(DU s.1 (L 62):ℚ) by
  rw[Ha,DU,← Gp];push_cast;refine HU fun a _=> ?_
  simp[Pi.single_apply,FY a s,MJ];rfl,
  Fj (Hj hb s.2)]
 by_cases h:s=0
 · subst h;simp
 · rw[show s.1.beq 0=false from I1 fun e=>h (LB e)];simp[Ne.symm h]
private def HN : Fin 7 → ℚ:=fun j=>(2:ℚ)⁻¹*(HX 6 j:ℚ)
private theorem FU (y : Fin 7 → ℚ) : Aa HN y = y 6:=by
 rw[show HN=Ab Bz from funext fun k=>by
  simp[HN,Ab,Bz,Pi.single_apply,FI k],Fi];rfl
private def Hb (u : I.weylGroup) (x : Fin 7 → ℚ) (s : Fin 7) : ℚ:=
 Aa (u.1.weightMap x) (I.coroot (G s))
private theorem Fa (u : I.weylGroup) (s : Fin 7) : Hb u HN s = (p
 (u⁻¹.1.indexEquiv (G s)) 6 : ℚ):=by
 unfold Hb;conv_lhs=>rw[← H0 u (G s),← GM u]
 rw[GN,FU];rfl
private theorem Fk (t : Fin 7) (u : I.weylGroup) (x : Fin 7 → ℚ) (s : Fin 7) : Hb
 (DQ t * u) x s = Hb u x s - Hb u x t * (Ao t s : ℚ):=by
 unfold Hb;change Aa (I.reflection _ _) _=_
 rw[I.reflection_apply,map_sub,M9,M4,LN,
  MD,← DY];rfl
private theorem H1 {u : I.weylGroup} (g : IsMinCosetRep Z v u) {i : Fin 126}
 (n : Z.IsPos i) (o : Z.toWeightBasisInt.repr (I.rootSpanMem ℤ i) v = 0) :
 Z.IsPos (u.1.indexEquiv i):=by
 classical
 refine Hx Z (univ.erase v) (fun j e=>g j (ne_of_mem_erase e)) n
  fun j e=>by
   rwa[show j=v by by_contra h;exact e (mem_erase.mpr ⟨h,mem_univ j⟩)]
private theorem He {e g : I.weylGroup} (o : IsMinCosetRep Z v e) (n :
 IsMinCosetRep Z v g) (t : ∀ s, Hb e HN s = Hb g HN s) : e = g:=by
 classical
 have q:e.1.weightMap HN=g.1.weightMap HN:=Function.LeftInverse.injective Ac<|
  LinearMap.ext fun y=>by
   rw[GK y,MA,MA];exact HU fun s _=>by
    simp only[← FK,M9];exact LS _ (t s)
 have D:(e⁻¹*g).1.weightMap HN=HN:= by
  change e⁻¹.1.weightMap (g.1.weightMap _)=_;rw[← q];change (e⁻¹*e).1.weightMap _=_;simp
 refine eq_of_inv_mul_eq_one (E2 (card_eq_zero.mpr (filter_eq_empty_iff.2
  fun i _ ⟨hp,hn⟩=>hn ?_)))
 set a:=(e⁻¹*g).1.indexEquiv i;have r:p a 6=p i 6:=Gk<|by
  change I.coroot a 6=I.coroot i 6
  rw[← FU (I.coroot a),← D,← GM (e⁻¹*g) i,GN,FU]
 rcases EA i hp with h0 | h1
 · by_contra E
   have h:=H1 o ((Fc Z a).mp E) (by
    rw[v,GO,show p (I6 I a) 6= -p a 6 from Int.cast_injective (
     congrFun (IL (P:=I) a) 6),r,← GO]
    exact neg_eq_zero.mpr h0)
   rw[KX,show e.1.indexEquiv a=g.1.indexEquiv i by
    change (e*(e⁻¹*g)).1.indexEquiv i=_;simp] at h
   exact(Fc Z _).mpr h (H1 n hp h0)
 · exact Fq (c:=6) (by rw[r,← GO];exact h1▸zero_lt_one)
private def Gg : U ℕ:=b (b (b (b (b (b (l 861330) (l 860882)) (b (l 828625) (l 599179))) (b (b
 (l 599627) (l 369809)) (l 832154))) (b (b (b (l 598746) (l 861267)) (b (l 829010) (l 602770))) (b
 (b (l 627859) (l 595539)) (l 341130)))) (b (b (b (b (l 570514) (l 566922)) (b (l 337043) (l
 599130))) (b (b (l 602771) (l 570451)) (l 340634))) (b (b (b (l 599131) (l 570066)) (b (l 631946)
 (l 828562))) (b (b (l 603218) (l 598683)) (l 365722))))) (b (b (b (b (b (l 369810) (l 566426)) (b
 (l 628306) (l 599241))) (b (b (l 599689) (l 595154)) (l 832650))) (b (b (b (l 599242) (l 861329))
 (b (l 631450) (l 627858))) (b (b (l 627921) (l 595601)) (l 857738)))) (b (b (b (b (l 595602) (l
 369362)) (b (l 337105) (l 599626))) (b (b (l 602833) (l 570513)) (l 857242))) (b (b (b (l 599193)
 (l 369747)) (b (l 337490) (l 337042))) (b (b (l 828563) (l 598745)) (l 366218)))))
private def FB : U ℕ:=b (b (b (b (b (b (l 0) (l 15055)) (b (l 6986) (l 23637))) (b (b (l 2694)
 (l 19346)) (l 11084))) (b (b (b (l 1732) (l 16528)) (b (l 9035) (l 26328))) (b (b (l 5384) (l
 21779)) (l 13198)))) (b (b (b (b (l 834) (l 16208)) (b (l 8074) (l 24214))) (b (b (l 4295) (l
 20306)) (l 12685))) (b (b (b (l 2181) (l 18257)) (b (l 10828) (l 27482))) (b (b (l 5769) (l
 22740)) (l 14222))))) (b (b (b (b (b (l 385) (l 15695)) (b (l 7434) (l 24150))) (b (b (l 4103) (l
 19730)) (l 11597))) (b (b (b (l 2117) (l 18449)) (b (l 8907) (l 26905))) (b (b (l 5897) (l 22292))
 (l 13070)))) (b (b (b (b (l 1283) (l 16784)) (b (l 8587) (l 25239))) (b (b (l 4808) (l 20819)) (l
 12557))) (b (b (b (l 3078) (l 18833)) (b (l 10636) (l 28059))) (b (b (l 6473) (l 23253)) (l
 15247)))))
private def Gm : U ℕ:=b (b (b (b (b (b (l 4398046511104) (l 155039790862368)) (b (l
 84013889161231) (l 212768486332209))) (b (b (l 35461418533641) (l 164216011625511)) (l
 115078053891224))) (b (b (b (l 17730705130116) (l 172770504217125)) (b (l 101744604613140) (l
 230499459865140))) (b (b (l 53294663927309) (l 195037246412333)) (l 110921616133404)))) (b (b (b (
 b (l 8831262294274) (l 150607940325538)) (b (l 66594042841363) (l 221633839880626))) (b (b (l
 44327300662539) (l 186069883131179)) (l 106454571191834))) (b (b (b (l 26596060759047) (l
 168339436114726)) (b (l 97621968784022) (l 243728233896758))) (b (b (l 62058280437518) (l
 203903128541231)) (l 119888169897886))))) (b (b (b (b (b (l 68990025857) (l 146175255138593)) (b (
 l 75457787807889) (l 217201163163568))) (b (b (l 39894095381384) (l 181738943485097)) (l
 123909054024729))) (b (b (b (l 22163384041989) (l 177203181081252)) (b (l 93189283597077) (l
 234965961628341))) (b (b (l 57727340791436) (l 199469923260076)) (l 137342652730781)))) (b (b (b (
 b (l 13297764057475) (l 142052619309475)) (b (l 71026719705490) (l 226066518792499))) (b (b (l
 48759977510282) (l 190502559995306)) (l 132875607789211))) (b (b (b (l 31028737590406) (l
 159783334761384)) (b (l 88757433060247) (l 239399177411511))) (b (b (l 79581212297104) (l
 208335805388974)) (l 128719170031391)))))
private def Dr (k s : ℕ) : ℤ:=(((Gg.z k>>>(3*s))%8:ℕ):ℤ)-2
private def Dn (k : ℕ) : ℕ:=FB.z k%64
private def Do (k : ℕ) : ℕ:=(FB.z k>>>6)%8
private def Hd (k : ℕ) : ℕ:=(FB.z k>>>9)%64
private def Dq (k s : ℕ) : ℕ:=(Gm.z k>>>(7*s))%128
private theorem GX (k s : ℕ) (hk : k < 56) (hs : s < 7) : Dq k s < 56:=Gn (A4
 (A4 (rfl:W 56 (fun m=>W 7 (fun t=>(Dq m t+1).ble 56))=true) k hk) s hs)
private def Hk : ℕ → ℕ → I.weylGroup
 | 0,_=>1
 | n+1,k=>if k=0 then 1 else DQ (FN (Do k))*Hk n (Hd k)
private def Dm (k : Fin 56) : I.weylGroup:=Hk (Dn k.1) k.1
private def Dh : I.weylGroup:=Dm 52
private def r : I.weylGroup:=Dm 55
private theorem GP {u : I.weylGroup} (n : IsMinCosetRep Z v u) (s : Fin 7) (g
 : Hb u HN s = 1) : IsMinCosetRep Z v (DQ s * u)∧weylLength Z (DQ s * u) =
 weylLength Z u + 1:=by
 let q:=Hg;rw[Fa] at g;refine⟨fun j h=>Gh Z (Da s) (n j h) fun e=> ?_,by
   rw[← q,mul_inv_rev,H7,← q u];have o:p _ 6=1:=Gk g
   exact KS Z u⁻¹ (Da s)
    (Fq (c:=6) (by change 0<p (u⁻¹.1.indexEquiv (G s)) 6;omega))⟩
 rcases G9 j with ⟨t,rfl⟩
 rw[show G s=u.1.indexEquiv (G t) from e.symm,GF] at g
 change (d t.1 (6:Fin 7).1:ℚ)=1 at g
 rw[DZ t 6,LO fun c:6=t=>h (c▸rfl)] at g;norm_num at g
private theorem Du (k : Fin 56) : IsMinCosetRep Z v (Dm k)∧weylLength Z
 (Dm k) = Dn k.1 ∧ ∀ s : Fin 7, Hb (Dm k) HN s = (Dr k.1 s.1 : ℚ):=by
 have K:W 56 (fun m=>m.beq 0 || ((Do m+1).ble 7&&(Hd m+1).ble 56&&(Dn m).beq (
  Dn (Hd m)+1)&&LV (Dr (Hd m) (Do m)) 1&&W 7 (fun s=>LV (Dr m
  s) (Dr (Hd m) s-Ap (Do m) s))))=true:=rfl
 have F:W 56 (fun m=>!((Dn m).beq 0) || m.beq 0)=true:=rfl
 have y:W 7 (fun s=>LV (d s 6) (Dr 0 s))=true:=rfl
 suffices ∀ n m,m<56→ Dn m=n→IsMinCosetRep Z v (Hk n m)∧weylLength Z (Hk n m)=
  n∧∀ s:Fin 7,Hb (Hk n m) HN s=(Dr m s.1:ℚ) from this _ k.1 k.2 rfl
 intro n;induction n with
 | zero =>
  intro m r t;obtain rfl:m=0:= by simpa[t] using Hj F r
  exact⟨fun j _=>Hy Z j,
   by classical exact card_eq_zero.mpr (filter_eq_empty_iff.2 fun _ _ ⟨p,n⟩=>n p),
   fun s=>(Fa 1 s).trans (LS Int.cast (Fj (Hj y s.2)))⟩
 | succ n H =>
  intro m r t;have o:m≠0:= by rintro rfl;cases t
  have h:=Hj K r
  simp only[I1 o,Bool.false_or,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,LW] at h
  rcases h with ⟨⟨⟨⟨q,J⟩,hln⟩,hw1⟩,hws⟩;rcases H _ J (by omega) with ⟨D,O,g⟩
  unfold Hk;rw[LO o,show FN (Do m)=⟨_,q⟩ from LB (LQ q)]
  have e:Hb (Hk n (Hd m)) HN ⟨_,q⟩=1:= by rw[g,hw1];rfl
  rcases GP D _ e with ⟨E,Q⟩;exact⟨E,by omega,fun s=>by
   rw[Fk,g,e,ML,Fj (Hj hws s.2)]
   push_cast;rfl⟩
private theorem Di : IsMinCosetRep Z v Dh:=(Du 52).1
private theorem Dk : weylLength Z Dh = 24:=(Du 52).2.1
private theorem De : IsMinCosetRep Z v r:=(Du 55).1
private theorem Dg : weylLength Z r = 27:=(Du 55).2.1
private theorem Dt : Injective Dm:=fun a c h=>
 LB<|H6 Gg rfl rfl a.2 c.2 fun s=>by
  have:Dr a.1 s.1=Dr c.1 s.1:=Int.cast_injective (α:=ℚ)<|by
   rw[← (Du a).2.2,← (Du c).2.2,h]
  unfold Dr at this;omega
private def Dp (k : Fin 56) (s : Fin 7) : Fin 56:=⟨Dq k.1 s.1,GX k.1 s.1 k.2 s.2⟩
private theorem GY (k : Fin 56) (s : Fin 7) (h : Dr k.1 s.1 = 1 ∨ Dr k.1 s.1 = -1) :
 DQ s * Dm k = Dm (Dp k s):=by
 let F:=Du
 have E:W 56 (fun m=>W 7 fun t=>!(LV (Dr m t) 1 || LV (Dr m t) (-1)) || W
  7 (fun q=>LV (Dr (Dq m t) q) (Dr m q-Dr m t*Ap t q)))=true:=rfl
 have g:∀ q:Fin 7,Dr (Dp k s).1 q.1=Dr k.1 q.1-Dr k.1 s.1*Ao s q:=
  fun q=>by
  have y:=Gl E k.2 s.2;rw[show (LV (Dr k.1 s.1) 1 || LV (Dr k.1 s.1) (-1))=true by
   simp[LW,h]] at y
  exact Fj (Hj y q.2)
 have r:∀ a c:Fin 56,Dr a.1 s.1=1→(∀ q:Fin 7,Dr c.1 q.1=Dr a.1 q.1-Ao s q)→
  DQ s*Dm a=Dm c:=fun a c e D=>He
   (GP (F a).1 s (by simp[(F a).2.2,e])).1
   (F c).1 fun q=>by simp[Fk,(F a).2.2,(F c).2.2,D,e]
 rcases h with e | e
 · exact r k _ e fun q=>by simpa[e] using g q
 · have n:Ao s s=2:=Fj (A4 (rfl:W 7 (fun t=>LV (Ap t t) 2)=true) s.1
    s.2)
   have o:Dr (Dp k s).1 s.1=1:= by have :=g s;rw[e,n] at this;omega
   rw[← r _ k o fun q=>by rw[g q,e];ring,← mul_assoc]
   simp[DQ,KP]
private theorem Ds (u : I.weylGroup) (hu : IsMinCosetRep Z v u) : ∃
 k : Fin 56, u = Dm k:=by
 let K:=Du
 suffices ∀ n w,IsMinCosetRep Z v w→weylLength Z w=n→∃ k,w=Dm k from this _ u hu
  rfl
 intro n;induction n with
 | zero => exact fun _ _ h=>⟨0,E2 h⟩
 | succ n E =>
  intro u hu H;rcases F6 Z (u:=u⁻¹) (by rw[Hg];omega) with ⟨
   j,g⟩
  rcases G9 j with ⟨s,rfl⟩;have J:=FT s u g
  rcases E (DQ s*u) (fun q F=>Gh Z (Da s) (hu q F) fun e=>g ((GF u q.1▸LS
   u⁻¹.1.indexEquiv e.symm)▸Hy Z q)) (by omega) with ⟨k,o⟩
  have D:u=DQ s*Dm k:= by rw[← o,← MI];simp[DQ,KP]
  have t:Z.IsPos ((Dm k)⁻¹.1.indexEquiv (G s)):= by
   rw[← o,mul_inv_rev,H7];exact(KX u⁻¹ (G s)).symm▸(Fc Z _).mp g
  have y:p ((Dm k)⁻¹.1.indexEquiv (G s)) 6=Dr k.1 s.1:=Gk ((Fa _
   s).symm.trans ((K k).2.2 s))
  rcases EA _ t with h0 | h1
  · exfalso;rw[v,GO,y] at h0
    have :u=Dm k:=He hu (K k).1 fun q=>by simp[D,Fk,(K k).2.2 s,h0]
    have r:weylLength Z (DQ s*u)=n:= by omega
    rw[this,← o,r] at H;omega
  · exact⟨_,D.trans (GY k s (.inl (by rw[← y,← GO];exact h1)))⟩
private theorem Dj (u : I.weylGroup) (hu : IsMinCosetRep Z
 v u) (hlen : weylLength Z u = 24) : u = Dh:=by
 rcases Ds u hu with ⟨k,rfl⟩;rw[(Du k).2.1] at hlen
 have h:=A4 (rfl:W 56 (fun m=>!((Dn m).beq 24) || m.beq 52)=true) k.1 k.2
 exact LS Dm (LB (by simpa[hlen] using h))
private def BS : Finset Z.support:=univ.erase v
private def B8 (v : Fin 56 → ℚ) : I.weylGroup →₀ ℚ :=
 let _:DecidableEq I.weylGroup:=Classical.decEq I.weylGroup
 ∑ k:Fin 56,v k•Finsupp.single (Dm k) (1:ℚ)
private def B9 (v : ℕ → ℤ) : I.weylGroup →₀ ℚ:=B8 (fun k=>(v
 k.1:ℚ))
private def BO : U (List ℕ):=b (b (b (b (b (b (l [1]) (l [35,36])) (b (l [19,20]) (l [
 49]))) (b (b (l [9,10]) (l [43])) (l [25,26,27]))) (b (b (b (l [5,6]) (l [37,39])) (b (l [23,24])
 (l [53]))) (b (b (l [13,15]) (l [45,46])) (l [31])))) (b (b (b (b (l [3]) (l [38])) (b (l [19]) (l
 [51]))) (b (b (l [11,12]) (l [43,44])) (l [28,30]))) (b (b (b (l [7,8]) (l [41,42])) (b (l [25]) (
 l [55]))) (b (b (l [17]) (l [47,48])) (l [31,33]))))) (b (b (b (b (b (l [2]) (l [34])) (b (l [20,
 21]) (l [51]))) (b (b (l [11]) (l [44])) (l [28,29]))) (b (b (b (l [8]) (l [40])) (b (l [22,24]) (
 l [54]))) (b (b (l [16,17]) (l [47])) (l [31,32])))) (b (b (b (b (l [4]) (l [38,39])) (b (l [23])
 (l [52]))) (b (b (l [13,14]) (l [45])) (l [29,30]))) (b (b (b (l [9]) (l [40,42])) (b (l [26]) (l
 []))) (b (b (l [16,18]) (l [49,50])) (l [34,35])))))
private def BP (v : ℕ → ℤ) (m : ℕ) : ℤ:=((BO.z m).map v).foldl (· + ·) 0
private def BQ (v : ℕ → ℤ) : ℕ → ℤ := let rec mk : ℕ → ℕ → ℕ → U ℤ
  | 0,o,_=>.l (BP v o)
  | d+1,o,st=>b (mk d o (2*st)) (mk d (o+st) (2*st))
 (mk 6 0 1).z
private theorem BR (v : ℕ → ℤ) (m : ℕ) (hm : m < 56) : BQ v m = BP v m:=
 by
 suffices ∀ d o e k,k<2^d→(BQ.mk v d o e).z k=BP v (o+e*k) by
  simpa[BQ] using this 6 0 1 m (by omega)
 intro d;induction d with
 | zero => intro _ _ k n;rw[show k=0 by omega];simp[BQ.mk,U.z]
 | succ d g =>
  intro o e k n;unfold BQ.mk U.z;have q:k/2<2^d:= by rw[pow_succ] at n;omega
  rcases LP k with h | h
  · simp only[h,show beq 0 1=false from rfl,cond,g _ _ _ q]
    rw[show 2*e*(k/2)=e*(2*(k/2)) by ring,show 2*(k/2)=k by omega]
  · simp only[h,show beq 1 1=true from rfl,cond,g _ _ _ q]
    rw[show o+e+2*e*(k/2)=o+e*(2*(k/2)+1) by ring,
     show 2*(k/2)+1=k by omega]
private theorem EC (u : I.weylGroup) (β : Fin 126) : u *
 ofIdx I β = ofIdx I (u.1.indexEquiv β) * u:=by
 apply LD;apply Equiv.weightHom_injective;ext x q;refine congrFun ?_ q
 change u.1.weightMap (I.reflection β x)=I.reflection _ (u.1.weightMap x)
 simp only[reflection_apply,map_sub,M9,G1];congr 2
 change Aa x _=Aa _ _;rw[← GM u β,GN]
private theorem H9 (u : I.weylGroup) (s : Fin 7) : u * ofIdx _ (I6 I
 (u⁻¹.1.indexEquiv (G s))) = DQ s * u:=by
 rw[EC,KX,KQ,H0];rfl
private theorem Gr (J : Finset Z.support) (T : Dual ℚ (Fin 7 → ℚ)) (c : Fin 7) (hc :
 ∀ i, T (I.coroot i) = p i c) (u : I.weylGroup) (E : Fin 7 → Prop)
 [DecidablePred E] (U : ∀ s, E s → p (I6 I (u⁻¹.1.indexEquiv (G
 s))) c = 1 ∧ A1 Z J (DQ s * u)) (hb : ∀ g ∈ AF Z u, p g c ≠ 0 →
 A1 Z J (u * ofIdx _ g) → Z.height (I6 I (u.1.indexEquiv g)) = 1 ∧
 ∀ s, I6 I (u.1.indexEquiv g) = G s → E s) : I9 Z J
 (KD Z T (single u (1 : ℚ))) = (univ.filter E).sum fun s => single (DQ s * u) (1 :
 ℚ):=by
 classical
 rw[Fn,MA];simp_rw[map_smul,GJ,hc]
 let S:=(AF Z u).filter fun g=>p g c≠0∧A1 Z J (u*ofIdx _ g)
 rw[show (AF Z u).sum (fun g=>(p g c:ℚ)•if A1 Z J (u*ofIdx _ g) then
  single (u*ofIdx _ g) (1:ℚ) else 0)=S.sum fun g=>(p g c:ℚ)•single (u*ofIdx _ g) 1 from (
  sum_subset (filter_subset _ _) fun g n hn=>by
   by_cases r:p g c=0
   · simp[r]
   · rw[LO fun q=>hn (mem_filter.mpr ⟨n,r,q⟩),MG]).symm.trans
  (HU fun g n=>by rw[LM (mem_filter.mp n).2.2])]
 symm;refine sum_bij (fun s _=>I6 I (u⁻¹.1.indexEquiv (G s))) (fun s o=>
  ?_) (fun _ _ _ _ e=>LB<|LS (fun x:Fin 126=>x.1)<|u⁻¹.1.indexEquiv.injective <|
   by simpa[I7] using LS (I6 I) e)
  (fun g n=> ?_) fun s o=> ?_
 · rcases U s (mem_filter.mp o).2 with ⟨h1,q⟩;have F:=Fq (c:=c) (h1▸zero_lt_one)
   exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,F,by
    rw[H9];exact(FT s u ((Fc Z _).mpr F)).symm⟩,
    by omega,(H9 u s).symm▸q⟩
 · rcases mem_filter.mp n with ⟨t,Q,q⟩;have O: ¬Z.IsPos (u.1.indexEquiv g):=fun F=>by
    rcases (FH t) with ⟨D,Y⟩;rcases F7 Z (u*ofIdx _ g) with ⟨y,K,r,_,V⟩
    rcases KV Z r K D (fun h=>(Fc Z _).mpr ((KX u g:(u*ofIdx _
     g).1.indexEquiv g=_)▸
      by rwa[V] at h) F)
     with ⟨K',a0,he⟩
    have :=KT Z y K';rw[← he,V,G7,r] at this;omega
   rcases hb g t Q q with ⟨hh,H⟩;rcases FO ((Fc Z _).mp O) hh with ⟨s,o⟩
   exact⟨s,mem_filter.mpr ⟨mem_univ _,H s o⟩,
    by rw[← o,KX,I7,GF]⟩
 · rw[(U s (mem_filter.mp o).2).1,Int.cast_one,MF,H9]
private theorem H2 {w : I.weylGroup} : A1 Z BS w↔IsMinCosetRep Z
 v w:=⟨fun h j hj=>h j (mem_erase.mpr ⟨hj,mem_univ j⟩),fun h j hj=>h j (ne_of_mem_erase hj)⟩
private theorem E8 (k : Fin 56) :
 let _ : DecidableEq I.weylGroup := Classical.decEq I.weylGroup
 I9 Z BS (KD Z Bz (Finsupp.single (Dm k) (1 : ℚ))) =
  (univ.filter fun s : Fin 7 => Dr k.1 s.1 = -1).sum fun s =>
   Finsupp.single (Dm (Dp k s)) (1 : ℚ) := by
 classical
 let V:=Du;let Y:=GY;intro;set u:=Dm k
 refine(Gr BS Bz 6 C0 u (fun s=>Dr k.1 s.1= -1) (fun s n=> ?_) fun e J H
  Q=> ?_).trans
  (HU fun s n=>by rw[Y k s (.inr (mem_filter.mp n).2)])
 · refine⟨Gk ?_,H2.mpr (Y k s (.inr n)▸(V _).1)⟩
   have E:=(Fa u s).symm.trans ((V k).2.2 s)
   have T:(p (I6 I _) 6:ℚ)= -(p _ 6:ℚ):=congrFun (IL (P:=
    I) (u⁻¹.1.indexEquiv (G s))) 6
   rw[T,E,n];push_cast;ring
 · rcases (FH J) with ⟨r,t⟩;have y:p e 6=1:= by
    rcases EA e r with h0 | E
    · exact absurd ((GO e 6).symm.trans h0) H
    · rw[← GO];exact E
   set g:=I6 I (u.1.indexEquiv e);rcases Ds _ (H2.mp Q) with ⟨m,q⟩
   have o:Aa (u.1.weightMap HN) (I.coroot g)= -1:= by
    rw[AE,← GM u e,map_neg,GN,FU];change -(p e 6:ℚ)= -1;simp[y]
   have F:∀ s,Hb (Dm m) HN s=Hb u HN s+Aa (I.root g) (I.coroot
    (G s)):=fun s=>by
    have O:∀ w:I.weylGroup,(w*ofIdx _ e).1.weightMap HN=w.1.weightMap HN-Aa (
     w.1.weightMap HN) (I.coroot (I6 I (w.1.indexEquiv
     e)))•I.root (I6 I (w.1.indexEquiv e)):=fun w=>by
     rw[EC,← KQ];rfl
    unfold Hb;rw[← q,O u,o,neg_one_smul,sub_neg_eq_add,MB];rfl
   let w (s:ℕ):ℤ:=[34,49,66,96,75,52,27].getD s 0;let η (f:Fin 7→ℚ):ℚ:=∑ s:Fin 7,w s.1*f s
   have S:W 56 (fun v=>LV (27-HP fun s=>w s*Dr v s) (2*Dn v))=true:=rfl
   have hη (v:Fin 56):27-η (Hb (Dm v) HN)=2*Dn v.1:= by
    have :=LS (Int.cast (R:=ℚ)) (Fj (Hj S v.2))
    rw[Int.cast_sub,← Gp] at this;push_cast at this;simpa only[η,(V v).2.2] using this
   have K:W 7 (fun a=>LV (HP fun s=>w s*Ap a s) 2)=true:=rfl
   have U:η (Hb (Dm m) HN)-η (Hb u HN)=2*Z.height g:= by
    simp only[η,F,mul_add,sum_add_distrib,add_sub_cancel_left,show ∀ s:Fin 7,Aa (
     I.root g) (I.coroot (G s))=∑ a,I.root g
     a*Ap a.1 s.1 from fun s=>by
       change Aa _ (I.root _)=_;simp[Ha,FK,Pi.single_apply,Ao],mul_sum]
    rw[sum_comm,show (Z.height g:ℚ)=∑ a,I.root g a by
     rw[Ht,show (univ:Finset Z.support)=univ.map ⟨Da,fun _ _ h=>GC.mp h⟩
      from
      Finset.ext fun j=>by simpa using let ⟨s,h⟩:=G9 j;⟨s,h.symm⟩,sum_map,Int.cast_sum]
     exact HU fun a _=>by change (Z.toWeightBasisInt.repr _ (Da a):ℚ)=_;rw[GO];rfl,
     mul_sum]
    refine HU fun a _=> ?_
    have D:=LS (Int.cast (R:=ℚ)) (Fj (Hj K a.2));rw[← Gp] at D;push_cast at D
    rw[← D,sum_mul];exact HU fun _ _=>by ring
   have :=hη m;have :=hη k
   have :(Dn m.1:ℚ)+1=Dn k.1:= by exact_mod_cast (V m).2.1▸q▸(V k).2.1▸t
   exact⟨by exact_mod_cast (show (Z.height g:ℚ)=1 by linarith),fun s n=>
    Gk (by rw[← (Du k).2.2 s];unfold Hb;rw[← n,o];norm_num)⟩
private def FE : List ℕ → Bool
 | []=>true | x :: xs=>!(xs.contains x)&&FE xs
private theorem Gc {L : List ℕ} : FE L = true → L.Nodup:=by
 induction L with
 | nil => exact fun _=>List.nodup_nil
 | cons _ _ e =>
  intro h;rcases G2 h with ⟨n,g⟩;exact nodup_cons.mpr ⟨fun m=>by simp[m] at n,e g⟩
private theorem Gs {n : ℕ} (J : Finset Z.support) (r : Dual ℚ (Fin 7 → ℚ)) (W : Fin n
 → I.weylGroup) (q : ℕ → ℕ → Bool) (g : ℕ → ℕ → ℕ) (o : ∀ k < n, ∀ s < 7, g k s < n) (t
 : ∀ k : Fin n, I9 Z J (KD Z r (single (W k) (1 : ℚ))) = (univ.filter fun
 s : Fin 7 => q k.1 s.1 = true).sum fun s => single (W ⟨g k.1 s.1, o k.1 k.2 s.1 s.2⟩) (1 : ℚ)) (v
 : Fin n → ℚ) : I9 Z J (KD Z r (∑ k, v k • single (W k) 1)) = ∑ m : Fin n,
 (∑ k : Fin n, ∑ s : Fin 7, if (q k.1 s.1 && (g k.1 s.1).beq m.1) = true then v k else 0) • single
 (W m) (1 : ℚ):=by
 simp_rw[map_sum,map_smul,t,sum_filter,smul_sum,sum_smul,ite_smul,zero_smul]
 trans ∑ k:Fin n,∑ s:Fin 7,∑ m:Fin n,if (q k.1 s.1&&(g k.1 s.1).beq m.1)=true then v k•single (W m)
  1 else 0
 · refine HU fun k _=>HU fun s _=> ?_
   by_cases h:q k.1 s.1=true
   · simp[h,Nat.beq_eq,show ∀ m:Fin n,g k.1 s.1=m.1↔(⟨g k.1 s.1,o k.1 k.2 s.1 s.2⟩:Fin n)=m from
      fun _=>⟨fun e=>LB e,LS Fin.val⟩]
   · simp[h]
 · conv_lhs=>arg 2;ext;rw[sum_comm]
   exact sum_comm
private theorem Gt {n : ℕ} (J : Finset Z.support) (e : Dual ℚ (Fin 7 → ℚ)) (q : ∀ j ∈
 J, e (I.coroot j.1) = 0) (W : Fin n → I.weylGroup) (r : ∀ k, A1
 Z J (W k)) (g : (Fin n → ℚ) → Fin n → ℚ) (o : ∀ v, I9 Z J (KD Z e (∑
 k, v k • single (W k) 1)) = ∑ k, g v k • single (W k) 1) (m : ℕ) (v : Fin n → ℚ) : I9
 Z J ((KD Z e^m) (∑ k, v k • single (W k) 1)) = ∑ k, g^[m] v k • single (W k) 1:=
 by
 induction m with
 | zero =>
  classical
  simp only[MV,End.one_apply,iterate_zero_apply,MA,
   M9];exact HU fun k _=>by rw[GJ,LM (r k)]
 | succ m h =>
  rw[MT,M3,IC Z J e q,h,o,
   iterate_succ_apply']
private theorem E7 (m : ℕ) (v : ℕ → ℤ) : I9 Z BS (((KD Z
 Bz)^m) (B9 v)) = B9 (BQ^[m] v):=by
 let st (u:Fin 56→ℚ) (r:Fin 56):ℚ:=∑ k:Fin 56,∑ s:Fin 7,if (LV (Dr k.1 s.1) (-1)&&(
  Dq k.1 s.1).beq r.1)=true then u k else 0
 have O:W 56 (fun r=>(BO.z r).all (fun k=>(k+1).ble 56)&&W 56 fun k=>LV ((
  BO.z r).count k) (HP fun s=>if LV (Dr k s) (-1)&&(Dq k s).beq r then 1
  else 0))=true:=rfl
 have J:st^[m] (fun k:Fin 56=>(v k.1:ℚ))=fun k=>(BQ^[m] v k.1:ℚ):= by
  induction m generalizing v with
  | zero => rfl
  | succ m q =>
   rw[iterate_succ_apply,iterate_succ_apply,← q];congr 1;funext r
   rcases G2 (Hj O r.2) with ⟨Q,K⟩
   have H:∀(L:List ℕ) (a:ℤ),(L.map v).foldl (· + ·) a=a+(L.map v).sum:=fun L=>by
    induction L with | nil=>simp | cons _ _ i=>intro;simp[i,MO]
   have E:∀ L:List ℕ,(∀ x∈L,x<56)→((L.map v).sum:ℚ)=∑ k:Fin 56,(L.count k.1:ℚ)*v k.1:=fun L=>by
    induction L with
    | nil => simp
    | cons x S o =>
     intro h;have n:=h x List.mem_cons_self
     rw[List.map_cons,List.sum_cons,Int.cast_add,o fun y t=>h y (List.mem_cons_of_mem x t),
      show (v x:ℚ)=∑ k:Fin 56,if (⟨x,n⟩:Fin 56)=k then (v k.1:ℚ) else 0 by simp,
      ← M7]
     exact HU fun k _=>by
      by_cases e:k.1=x
      · subst e;rw[LM rfl,List.count_cons_self,Nat.cast_succ];ring
      · rw[LO fun c:(⟨x,_⟩:Fin 56)=k=>e (LS Fin.val c.symm),List.count_cons_of_ne (
         Ne.symm e),MR]
   rw[BR v r.1 r.2,BP,H,MR,E _ fun x n=>Gn (List.all_eq_true.mp Q x n)]
   refine HU fun k _=> ?_
   have g:=LS (Int.cast (R:=ℚ)) (Fj (Hj K k.2));rw[← Gp] at g;push_cast at g;rw[g,sum_mul]
   exact HU fun s _=>by split_ifs<;>simp
 unfold B9 B8;rw[← J];exact Gt BS Bz (fun j F=>by
  rcases G9 j with ⟨s,rfl⟩;change (d s.1 (6:Fin 7).1:ℚ)=0
  rw[DZ s 6,LO fun c:6=s=>ne_of_mem_erase F (c▸rfl),Int.cast_zero])
  Dm (fun k=>H2.mpr (Du k).1) st
  (Gs BS Bz Dm (fun k s=>LV (Dr k s) (-1)) Dq (fun k g s D=>GX k s g D)
   fun k=>(E8 k).trans (sum_congr (by ext;simp[LW]) fun _ _=>rfl)) m _
private def Fd : Finset Z.support:=(univ.erase v).erase (Da 0)
private theorem HA {s : Fin 7} (h0 : s ≠ 0) (h6 : s ≠ 6) : Da s ∈ Fd:=mem_erase.mpr ⟨
 GC.not.mpr h0,mem_erase.mpr ⟨GC.not.mpr h6,mem_univ _⟩⟩
private def G4 (u : I.weylGroup) : Finset (Fin 126):=(inversionSet
 Z u).filter fun i=>0<p i 0
private def G6 (u : I.weylGroup) : Finset (Fin 126):=(inversionSet
 Z u).filter fun i=>p i 0=0
private def G0 : Finset (Fin 126):=univ.filter fun i:Fin 126=>i.1<63∧p i 0=0∧p i 6=1
private theorem Gu (S : Finset (Fin 126)) (p : ℕ → Bool) (L : List ℕ) (t : (FE L && L.all (fun k
 => (k + 1).ble 63) && W 63 fun k => A7 (p k) (L.contains k)) = true) (r : ∀ i : Fin 126, i ∈
 S↔i.1 < 63 ∧ p i.1 = true) : S.card = L.length:=by
 rcases G2 t with ⟨D,q⟩;rcases G2 D with ⟨o,g⟩
 have y:∀ k∈L,k<126:=fun k s=>Nat.lt_trans (Gn (List.all_eq_true.mp g k s)) (by omega)
 rw[show S=(L.pmap (fun k h=>(⟨k,h⟩:Fin 126)) y).toFinset from Finset.ext fun i=>by
  rw[r,List.mem_toFinset,List.mem_pmap]
  refine⟨fun ⟨hi,hp⟩=>⟨i.1,List.contains_iff_mem.mp ((A8 (Hj q hi)).symm.trans hp),rfl⟩,fun ⟨
   a,ha,e⟩=> ?_⟩
  subst e;have n:=Gn (List.all_eq_true.mp g a ha)
  exact⟨n,(A8 (Hj q n)).trans (List.contains_iff_mem.mpr ha)⟩,
  List.toFinset_card_of_nodup ((Gc o).pmap fun _ _ _ _=>LS Fin.val),
  List.length_pmap]
private theorem Gj : G0.card = 10:=
 Gu G0 (fun k=>LV (L k 0) 0&&LV (L k 6) 1) [6,7,13,19,25,26,31,36,41,45] rfl fun
  i=>by
   unfold G0;rw[mem_filter]
   simp only[mem_univ,true_and,p,d,Bool.and_eq_true,LW]
   by_cases h:i.1<63<;>simp[h]
private theorem Aw : (AC Z v).card = 27:=
 Gu _ (fun k=>LV (L k 6) 1) [6,7,13,19,25,26,31,33,36,38,41,42,45,46,47,49,50,52,53,55,56,
  57,58,59,60,61,62] rfl fun i=>by
  classical
  unfold AC;rw[mem_filter];simp only[mem_univ,true_and,EB,v,
   Eh,p,d,LW];by_cases h:i.1<63<;>simp[h]
private theorem HB {u : I.weylGroup} (y : A1 Z Fd u) : weylLength Z
 u = (G4 u).card + (G6 u).card∧G6 u ⊆ G0:=by
 classical
 refine⟨?_,fun i g=> ?_⟩
 · rw[weylLength,← card_union_of_disjoint (disjoint_left.mpr fun _ a c=>by
    have :=(FH a);have :=(FH c);omega)]
   congr 1;refine Finset.ext fun i=> ?_
   simp only[mem_union,G4,G6];rw[mem_filter,mem_filter]
   refine⟨fun g=> ?_,fun h=>h.elim And.left And.left⟩
   have o:0≤p i 0:= by
    simp only[p,d,LM ((Gb i).mp (FH g).1),L];omega
   exact(lt_or_eq_of_le o).elim (fun h=>Or.inl ⟨g,h⟩) fun e=>Or.inr ⟨g,e.symm⟩
 · rcases mem_filter.mp g with ⟨t,o⟩;rcases (FH t) with ⟨n,D⟩
   refine mem_filter.mpr ⟨mem_univ _,(Gb i).mp n,o,(GO i 6).symm.trans ((EA i
    n).resolve_left fun F=>D (Hx Z Fd y n fun j E=> ?_))⟩
   rcases G9 j with ⟨s,rfl⟩;by_cases r:s=0
   · subst r;rwa[GO]
   · by_cases q:s=6
     · subst q;exact F
     · exact absurd (HA r q) E
private def GG (m : ℕ) : ℕ:=(0x270d38b2d38844854c04c80c808421024205b40b96321a>>>(3*m))%8
private theorem H3 (i : Fin 126) : (p i 0 : ℚ) = Aa (I.root 62)
 (I.coroot i):=LI Ff (I.coroot i)
private theorem HC {u : I.weylGroup} {m : ℕ} (hm : m < 63) (hu : u.1.indexEquiv 62 =
 ⟨m, by omega⟩) (s : Fin 7) : p (I6 I (u⁻¹.1.indexEquiv (G s))) 0
 =
 -DU s.1 (L m):=
 Gk<|by
  rw[H3,AE,← GM u⁻¹ (G s),map_neg,show I.root 62=
   u⁻¹.1.weightMap (I.root ⟨m,by omega⟩) by rw[← hu,G1,GF],GN,Int.cast_neg]
  congr 1;change Aa (DP _) (DP ⟨s.1,by omega⟩)=_
  rw[Ae];exact LS Int.cast ((CQ s _).trans (LS (DU
   s.1) (funext fun _=>LM hm)))
private theorem FC (u : I.weylGroup) {k : ℕ} (E : k < 63) (F : u.1.indexEquiv 62 = ⟨k,
 by omega⟩) : (G4 u).card + (HP (L k)).toNat = 17:=by
 classical
 let a0:=Hy Z
 have V:W 63 (fun m=>m.beq 62 ||
  ((GG m+1).ble 7&&LV (DU (GG m) (L m)) (-1) &&
   ble (DT (GG m) m+1) 63 &&
   LV (HP (L (DT (GG m) m))) (HP (L m)+1)))=true:=rfl
 have q:W 63 (fun m=>Li 0 (HP (L m))&&Li (HP (L m)) 18 &&
  (!(LV (HP (L m)) 17) || m.beq 62))=true:=rfl
 generalize hd:17-(HP (L k)).toNat=d
 induction d generalizing u k with
 | zero =>
  have r:=Hj q E;simp only[Bool.and_eq_true,Bool.or_eq_true,Lj,Nat.beq_eq] at r
  have D:HP (L k)=17:= by omega
  obtain rfl:k=62:=r.2.resolve_left (by simp[D,LX])
  rw[show G4 u=∅ from eq_empty_iff_forall_notMem.mpr fun i U=>by
   rcases mem_filter.mp U with ⟨S,h0⟩
   refine(FH S).2 (Fq (c:=0) ?_)
   have :p (u.1.indexEquiv i) 0=p i 0:=Gk <| by
    rw[H3,H3,← GM u i]
    conv_lhs=>rw[show (62:Fin 126)=u.1.indexEquiv 62 from F.symm,← G1]
    exact GN u _ _
   omega,card_empty,zero_add,D];rfl
 | succ d Q =>
  have J:k≠62:= by rintro rfl;cases hd
  have h:=Hj V E;simp only[I1 J,Bool.false_or,Bool.and_eq_true,Nat.ble_eq,LW] at h
  rcases h with ⟨⟨⟨D,H⟩,r⟩,hsm⟩
  set s:Fin 7:=⟨_,D⟩;set m:=DT s.1 k
  have O:=Hj q E;have K:=Hj q r;simp only[Bool.and_eq_true,Lj] at O K
  have :=Q (DQ s*u) r (by
   change I.reflectionPerm (G s) (u.1.indexEquiv 62)=_
   rw[F];exact I.root.injective
    ((I.reflectionPerm_root _ _).symm.trans (DS s ⟨k,by omega⟩).symm))
   (by omega)
  set n:=I6 I (u⁻¹.1.indexEquiv (G s))
  have t:p n 0=1:= by rw[HC E F s,H];rfl
  have o:=Fq (t ▸ zero_lt_one)
  have g:u.1.indexEquiv n=I6 I (G s):= by rw[KX,H0]
  have y:Z.IsPos ((DQ s*u).1.indexEquiv n):= by
   change Z.IsPos ((DQ s).1.indexEquiv (u.1.indexEquiv n))
   rw[g,KX];change Z.IsPos (I6 I (I6 I _))
   rw[I7];exact a0 (Da s)
  rw[show G4 u=insert n (G4 (DQ s*u)) from Finset.ext fun i=>by
   simp only[G4,inversionSet,mem_filter,mem_univ,true_and,mem_insert]
   by_cases e:i=n
   · subst e;exact iff_of_true ⟨⟨o,fun h=>(Fc Z _).mpr
      (g ▸ h) (a0 (Da s))⟩,by omega⟩ (.inl rfl)
   · simp only[e,false_or];refine and_congr_left fun _=>and_congr_right fun Y=>not_congr
      ⟨fun h=>Gh Z (Da s) h fun c:_=G s=>
       (Fc Z n).mpr (by
        rwa [show I6 I n=i by rw[I7,← c,GF]]) o,
       fun h=> ?_⟩
     by_contra T
     exact(Fc Z _).mpr (KX (DQ s) (u.1.indexEquiv i) ▸
      Gh Z (Da s) ((Fc Z _).mp T)
       fun c:I6 I _=G s=>e (u.1.indexEquiv.injective
        (by rw[g,← c,I7]))) h,
   card_insert_of_notMem fun h=>(mem_filter.mp (mem_filter.mp h).1).2.2 y];omega
private def GH : List ℕ → ℕ | [] => 0 | x :: xs => (GH xs <<< 360) + x
private def GA : ℕ:=GH [
 0x89d66b123599005175c0195d6006b754016dd4cc4d74c008e10002583c00ae0ed01d834001e49000b920000684,
 0x654a005ad27b95d49804e525b53d490045d63011b58b04356100fb582f3b55f00a167802ed9d00a767002ad9bc,
 0x30da29b4358e5b0d008dc739a3d1ca786c7101f92c297f4afa9ed2ba872cad01bb3b006a4ebb1ad3aab634e901,
 0x4b00af93bd2fd5ee6cf1ab637b7abaee9caa3b9869cfe1fa2bf7026]
private def HR (r : ℕ) : ℕ:=(GA>>>(26*r))%64
private def Fl (r : ℕ) : ℕ:=(GA>>>(26*r+6))%32
private def FL (r : ℕ) : ℕ:=(GA>>>(26*r+11))%8
private def Hi (r : ℕ) : ℕ:=(GA>>>(26*r+14))%64
private def Fr : ℕ → ℕ → ℕ
 | 0,_ | _,0=>0x1f40021c180c6
 | d+1,r+1=>match Fr d (Hi (r+1)) with
  | 0=>0
  | p+1=>let f q:=DT (FL (r+1)) (((p+1)>>>(7*q))%128)
   f 0+(f 1<<<7)+(f 2<<<14)+(f 3<<<21)+(f 4<<<28)+(f 5<<<35)+(f 6<<<42)
private def HO (r s : ℕ) : ℕ:=(Fr 16 r>>>(7*s))%128
private def Fs : ℕ:=GH [
 0xfff390ffffff30dfff27ffcaffffc8ffffca2c7ffffc827fffffc7ffffff13ffc51bf0fffc4ffffff07f0bffff,
 0xfd4ffffff57ffd3ffffff592fff4fffd5ffffff4bffffffffff494fd0ffffd1fff3bf3fffd137ffff3bffccfff,
 0xfddffffdcfffffffdefff73ffff77f6bffdbfff67ffdaffffffffffff67f5ff63ffff6bffff5fffd9fd5fd6fff,
 0xffffe4fff97fffffffffffe48bf8ffffffe1ffffe3ffffff87f8bffff83fffffe1fdffffffffddfdefdfffffff,
 0xfecfffb7fafffffffffffabffffaffffffeaffffe8ffffffa7ffe7fe8ffffffffffe7fff97ffe6fffffffe5fff,
 0xffffffffffffffffffff1ffffffc3fffffffbffffffffbbfffffffffffffbbffedfffffffff]
private def Hc (r : ℕ) : ℕ:=(GA>>>(26*r+20))%64
private def HZ (r : ℕ) : Bool:=((0x3fdb732943088>>>r)%2).beq 1
private def Fw (r s : ℕ) : ℕ:=(Fs>>>(42*r+6*s))%64%50
private def HY (r s : ℕ) : Bool:=((Fs>>>(42*r+6*s))%64+1).ble 50
private def HD : ℕ:=GH [
 0x6902800501e02d00a01e00500f00a00a014003004002008006006001002003003003001001002001001001001,
 0xabeabeabeabe67244c22644c04b1db27104b1900e104b08c0b9028023028]
private def G5 (r : ℕ) : ℤ:=(((HD>>>(12*r))%4096:ℕ):ℤ)
private def Fx : U ℤ:=b (b (b (b (b (b (l 0) (l 0)) (b (l 0) (l (-10)))) (b (b (l 0) (l 40)) (
 l 0))) (b (b (b (l 0) (l 0)) (b (l 0) (l 1))) (b (b (l 0) (l (-105))) (l 1100)))) (b (b (b (b (l
 0) (l 475)) (b (l 2750) (l 6))) (b (b (l 0) (l 185)) (l (-2750)))) (b (b (b (l 0) (l (-400))) (b (
 l 0) (l 0))) (b (b (l 0) (l 45)) (l 1650))))) (b (b (b (b (b (l 0) (l (-550))) (b (l 0) (l 6))) (b
 (b (l 0) (l 140)) (l 0))) (b (b (b (l 0) (l 0)) (b (l 0) (l 0))) (b (b (l 0) (l 30)) (l 0)))) (b (
 b (b (b (l 0) (l 625)) (b (l (-2750)) (l (-3)))) (b (b (l 0) (l (-40))) (l 0))) (b (b (b (l 0) (l
 (-225))) (b (l 2750) (l 0))) (b (b (l 0) (l (-20))) (l (-1100))))))
private def DW (k : ℕ) : ℤ:=Fx.z k
private theorem Fb (r : ℕ) (hr : r < 50) : HR r < 63:=Gn (A4 (rfl:W 50 (fun m=>(
 HR m+1).ble 63)=true) r hr)
private def GQ (r : Fin 50) (s : Fin 7) : Fin 126:=⟨HO r.1 s.1,Gn (A4 (A4 (
 rfl:W 50 (fun m=>W 7 fun t=>(HO m t+1).ble 126)=true) r.1 r.2) s.1 s.2)⟩
private def HT : I.weylGroup:=Dh*DQ 2*DQ 0
private theorem DV (t : Fin 7) (i : Fin 126) : (DQ t).1.indexEquiv i = HV t i:=
 I.root.injective<|(G1 (DQ t) i).symm.trans<|(I.reflection_apply (i:=
 G t) (x:=I.root i)).trans (DS t i).symm
private def HW : List ℕ → ℕ → ℕ
 | [],i=>i | s :: ss,i=>DT s (HW ss i)
private def Fo : List ℕ:=[3,2,1,3,4,5,6,0,2,3,4,5,1,3,4,2,3,0,2,1,3,4,5,6]
private theorem Gv (s : Fin 7) : (Dh.1.indexEquiv (G s)).1 = HW Fo s.1:=by
 let g:ℕ→ℕ→ List ℕ:=Nat.rec (fun _=>[]) fun _ f k=>if k=0 then [] else Do k :: f (Hd k)
 have E:W 56 (fun m=>m.beq 0 || ((Do m+1).ble 7&&(Hd m+1).ble 56&&(Dn m).beq (
  Dn (Hd m)+1)))=true:=rfl
 suffices ∀ n m,m<56→ Dn m=n→∀ i,((Hk n m).1.indexEquiv i).1=HW (g n m) i.1 from
  by have q:=this 24 52 (by omega) rfl (G s)
     have H:g 24 52=Fo:=rfl;have F:Dh=Hk 24 52:=rfl
     rw[H] at q;change _=HW _ (G s).1;rw[← q,F]
 intro n;induction n with
 | zero => exact fun _ _ _ _=>rfl
 | succ n r =>
  intro m y D i;have e:m≠0:= by rintro rfl;cases D
  have h:=Hj E y
  simp only[I1 e,Bool.false_or,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  rcases h with ⟨⟨o,t⟩,hln⟩;unfold Hk;rw[LO e,show FN (Do m)=⟨_,o⟩ from LB (LQ o)]
  change ((DQ ⟨_,o⟩).1.indexEquiv _).1=_;rw[DV];change DT _ _=_
  simp only[r _ t (by omega),g,LO e,HW]
private theorem H4 (u : I.weylGroup) (f : ℕ → ℕ) (h : ∀ s : Fin 7, (u.1.indexEquiv
 (G s)).1 = f s.1) (i : Fin 126) (q : Fin 7) : p (u.1.indexEquiv i) q = HP fun s
 => d i.1 s * d (f s) q.1:=by
 have g:I.root (u.1.indexEquiv i)=∑ s:Fin 7,d i.1 s.1•I.root (
  u.1.indexEquiv (G s)):= by
  rw[← G1,show I.root i=∑ s:Fin 7,d i.1 s.1•I.root (G s)
   from funext fun m=>by
   simp only[Finset.sum_apply,Pi.smul_apply,FK,← Int.cast_smul_eq_zsmul ℚ,MD,
    Pi.single_apply,mul_ite,MK,MM,sum_ite_eq,mem_univ,↓reduceIte]
   rfl,map_sum];exact HU fun s _=>by rw[map_zsmul,G1]
 refine Gk ?_
 have e:=congrFun g q;simp only[Finset.sum_apply,Pi.smul_apply,← Int.cast_smul_eq_zsmul ℚ,MD] at e
 change I.root _ q=_;rw[e,← Gp];push_cast
 exact HU fun s _=>LS (fun x=>_*(d x q.1:ℚ)) (h s)
private def Fg (w0 : I.weylGroup) : ℕ → ℕ → I.weylGroup
 | 0,_=>w0
 | n+1,r=>if r=0 then w0 else DQ (FN (FL r))*Fg w0 n (Hi r)
private def FP (r : Fin 50) : I.weylGroup:=Fg HT (26-Fl r.1) r.1
private theorem GR (r : Fin 50) : (∀ s : Fin 7, (FP r).1.indexEquiv (G s) = GQ r s)∧
 A1 Z Fd (FP r)∧(FP r).1.indexEquiv 62 = ⟨HR r.1, Nat.lt_trans (Fb r.1 r.2) (by
 omega)⟩∧weylLength Z (FP r) = Fl r.1:=by
 let a4:=DV;let a3:=I.weylGroup
 have a1:W 50 (fun m=>m.beq 0 || ((FL m+1).ble 7&&(Hi m+1).ble 50&&(26-Fl m).beq (26-Fl (Hi
  m)+1)&&W 7 (fun s=>beq (DT (FL m) (HO (Hi m) s)) (HO m s))&&beq (DT
  (FL m) (HR (Hi m))) (HR m)))=true:=rfl
 have a2:W 50 (fun m=>!((26-Fl m).beq 0) || m.beq 0)=true:=rfl
 have O:∀ s,HT.1.indexEquiv (G s)=GQ 0 s:=fun s=>by
  have hb:W 7 (fun a=>W 7 fun q=>LV (HP fun t=>d (DT 2 (DT 0 a))
   t*d (HW Fo t) q) (d (HO 0 a) q))=true:=rfl
  refine I.root.injective (funext fun q=> ?_)
  have E:∀ u:a3,((u*DQ 2*DQ 0).1.indexEquiv (G s))=u.1.indexEquiv (HV 2 (HV 0 (
   G s))):=fun u=>by
   change u.1.indexEquiv ((DQ 2).1.indexEquiv ((DQ 0).1.indexEquiv _))=_;rw[a4,a4]
  have he:HT=Dh*DQ 2*DQ 0:=rfl;change (p _ q:ℚ)=_;rw[he,E Dh]
  have V:∀ u:a3,(∀ t:Fin 7,(u.1.indexEquiv (G t)).1=HW Fo t.1)→ p (u.1.indexEquiv
   (HV 2 (HV 0 (G s)))) q=d (HO 0 s.1) q.1:=fun u D=>(H4 u _ D _ q).trans (
   Fj (Gl hb s.2 q.2))
  exact LS Int.cast (V Dh Gv)
 have ha:∀ n m (E:m<50),26-Fl m=n→(∀ s,(Fg HT n m).1.indexEquiv (G s)=GQ ⟨m,E⟩ s)∧((
  Fg HT n m).1.indexEquiv 62).1=HR m:=fun n=>by
  induction n with
  | zero =>
   intro m E g;obtain rfl:m=0:= by simpa[g] using Hj a2 E
   exact⟨O,LS Fin.val<|I.root.injective
    (a₂:=⟨HR 0,by have :=Fb 0 E;omega⟩) <|
    funext fun q=>LS (Int.cast (R:=ℚ))<|(H4 HT _ (fun s=>LS Fin.val (O s)) 62
     q).trans<|Fj (A4 (rfl:W 7 (fun q=>LV (HP fun t=>d 62 t*d (HO 0
     t) q) (d (HR 0) q))=true) q.1 q.2)⟩
  | succ n ih =>
   intro m E g;have Q:m≠0:= by rintro rfl;cases g
   have h:=Hj a1 E
   simp only[I1 Q,Bool.false_or,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
   rcases h with ⟨⟨⟨⟨o,J⟩,hln⟩,H⟩,D⟩;rcases ih _ J (by omega) with ⟨it,iu⟩
   unfold Fg;rw[LO Q,show FN (FL m)=⟨_,o⟩ from LB (LQ o)]
   have S:∀ i,((DQ ⟨_,o⟩*Fg HT n (Hi m)).1.indexEquiv i).1=DT (FL m) ((Fg HT n (Hi
    m)).1.indexEquiv i).1:=fun i=>by
    change ((DQ ⟨_,o⟩).1.indexEquiv _).1=_;rw[a4];rfl
   exact⟨fun s=>LB (by rw[S,it s];exact G3 (Hj H s.2)),
    by rw[S,iu,D]⟩
 rcases ha _ r.1 r.2 rfl with ⟨H,D⟩
 have y:=A4 (rfl:W 50 (fun m=>W 7 (fun s=>s.beq 0 || s.beq 6 || (HO m s+1).ble
  63)&&A5 7 (fun q=>Li (HP fun t=>d 45 t*d (HO m t) q) 0)&&beq (Fl m+(HP
  (L (HR m))).toNat) 27)=true) r.1 r.2
 simp only[Bool.and_eq_true,Nat.beq_eq] at y;have F:A1 Z Fd (FP r):=fun j hj=>by
  rcases G9 j with ⟨s,rfl⟩;have h0:s.1≠0:=fun e=>ne_of_mem_erase hj (GC.mpr (LB e))
  have h6:s.1≠6:=fun e=>ne_of_mem_erase (mem_of_mem_erase hj) (GC.mpr (LB e))
  have o:=A4 y.1.1 s.1 s.2
  simp only[I1 h0,I1 h6,Bool.false_or,Nat.ble_eq] at o
  exact(Gb _).mpr ((H s).symm▸o)
 have K:(FP r).1.indexEquiv 62=⟨HR r.1,by have :=Fb r.1 r.2;omega⟩:=
  LB D
 refine⟨H,F,K,?_⟩
 have Y:(G6 (FP r)).card=10:= by
  classical
  let u:=FP r;have D:A1 Z Fd u:=F
  have a0: ¬Z.IsPos (u.1.indexEquiv 45):=fun J=>by
   rcases A6 y.1.2 with ⟨q,hq,g⟩;have :=(Lj _ _).mp g
   have :=(GZ Z _).mp J (Da ⟨q,hq⟩)
   rw[GO,H4 u (HO r.1) (fun s=>LS Fin.val (H s)) 45 ⟨q,hq⟩] at this
   change 0≤HP fun t=>d 45 t*d (HO r.1 t) q at this;omega
  have hb:W 63 (fun k=>!(LV (L k 0) 0&&LV (L k 6) 1) || W 7 fun s=>Gi (
   L 45 s-L k s))=true:=rfl
  rw[show G6 u=G0 from Subset.antisymm (HB D).2 fun i hi=>by
   rcases (FH hi) with ⟨g,h0,h6⟩
   refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(Gb i).mpr g,fun J=>a0 ?_⟩,h0⟩
   have o:I.rootSpanMem ℤ (u.1.indexEquiv 45)=I.rootSpanMem ℤ (
    u.1.indexEquiv i)+∑ s,(L 45 s.1-L i.1 s.1)•I.rootSpanMem ℤ (
    u.1.indexEquiv (G s)):=LD (by
    simp only[Submodule.coe_add,AddSubmonoidClass.coe_finsetSum,val_smul,← G1 u,←
     map_zsmul,← MA,← MB];congr 1
    rw[show (45:Fin 126)=⟨45,by omega⟩ from rfl,H8 45 (by omega),
     show i=⟨i.1,by omega⟩ from rfl,H8 i.1 g,← M7]
    exact HU fun s _=>by rw[← add_smul,add_sub_cancel])
   refine(GZ Z _).mpr fun q=> ?_
   rw[o,MB,MA,Finsupp.coe_add,Pi.add_apply,finsetSum_apply]
   refine add_nonneg ((GZ Z _).mp J q) (sum_nonneg fun s _=> ?_)
   simp only[map_zsmul,Finsupp.coe_smul,Pi.smul_apply,MD]
   have U:L i.1 0=0:= by simpa[p,d,g] using h0
   have T:L i.1 6=1:= by simpa[p,d,g] using h6
   by_cases s0:s=0
   · subst s0;change _*_≥0;rw[show (0:Fin 7).1=0 from rfl,U,show L 45 0=0 from rfl];simp
   · by_cases s6:s=6
     · subst s6;change _*_≥0;rw[show (6:Fin 7).1=6 from rfl,T]
       rw[show L 45 6=1 from rfl];simp
     · have hd:=Hj hb g;simp only[U,T,LX,Bool.and_self,Bool.not_true,Bool.false_or] at hd
       exact mul_nonneg ((Gf _).mp (Hj hd s.2)) ((GZ Z _).mp (D _ (HA s0 s6)) q),Gj]
 rw[(HB F).1,Y];have :=FC (FP r) (Fb r.1 r.2) K;have :=y.2;omega
private theorem Gd (r : Fin 50) (s : Fin 7) : (DU s.1 (L (HR r.1)) < 0 ∧ A1
 Z Fd (DQ s * FP r))↔HY r.1 s.1 = true:=by
 let f (m t q:ℕ):=ble (DT t (HO m q)+1) 63
 have H:W 50 (fun m=>W 7 fun t=>A7 (Li (DU t (L (HR m))) 0&&f m t 1&&f m t
  2&&f m t 3&&f m t 4&&f m t 5) (HY m t))=true:=rfl
 rw[← A8 (Gl H r.2 s.2)];simp only[f,Bool.and_eq_true,Lj,Nat.ble_eq,and_assoc]
 suffices ∀ u:I.weylGroup,(∀ q,u.1.indexEquiv (G q)=GQ r q)→(A1
  Z Fd (DQ s*u)↔f r.1 s.1 1=true∧f r.1 s.1 2=true∧f r.1 s.1 3=true∧f r.1 s.1 4=true∧f r.1
  s.1 5=true) by
  simp only[this (FP r) (GR r).1,f,Nat.ble_eq]
 intro u F
 have E:∀ q:Fin 7,Z.IsPos ((DQ s*u).1.indexEquiv (G q))↔DT s.1 (HO r.1 q.1)+
  1≤63:=fun q=>by
  rw[Gb,show ((DQ s*u).1.indexEquiv (G q)).1=DT s.1 (HO r.1 q.1) by
   change ((DQ s).1.indexEquiv _).1=_;rw[DV,F];rfl];omega
 have g:∀(h:A1 Z Fd (DQ s*u)) (n:ℕ) (D:0<n) (y:n<6),
  DT s.1 (HO r.1 n)+1≤63:=fun h n D y=>(E ⟨n,by omega⟩).mp
  (h (Da ⟨n,by omega⟩)
   (HA (fun e=>by have :=LS Fin.val e;change n=0 at this;omega)
    (fun e=>by have :=LS Fin.val e;change n=6 at this;omega)))
 simp only[f,Nat.ble_eq];refine⟨fun h=>⟨g h 1 (by omega) (by omega),g h 2 (by omega) (by omega),g
  h 3 (by omega) (by omega),g h 4 (by omega) (by omega),g h 5 (by omega) (by omega)⟩,fun ⟨D,h2,h3,
  h4,y⟩ j hj=> ?_⟩
 rcases G9 j with ⟨⟨q,o⟩,rfl⟩;apply (E ⟨q,o⟩).mpr;rcases q with _ | _ | _ | _ | _ | _ | _ | q
 exacts[absurd rfl (ne_of_mem_erase hj),D,h2,h3,h4,y,absurd rfl (ne_of_mem_erase (mem_of_mem_erase
  hj)),absurd o (by omega)]
private def FM (v : Fin 50 → ℚ) : I.weylGroup →₀ ℚ:=∑ r:Fin 50,v
 r•single (FP r) 1
private def Jx : ℕ → (ℕ → ℤ) → ℤ | 0, _ => 0 | n + 1, f => Jx n f + f n
private theorem Ft (n) (f : ℕ → ℤ) : (Jx n f : ℚ) = ∑ k : Fin n, f k.1:=by
 induction n with | zero=>simp[Jx] | succ n i=>simp[sum_univ_castSucc,Jx,i]
private def FW (r : Fin 50) : Fin 56:=⟨Hc r.1,Gn (A4 (rfl:W 50 (fun m=>(Hc m+
 1).ble 56)=true) r.1 r.2)⟩
private theorem HE (m : ℕ) : I9 Z Fd ((KD Z FV^m) (FM (Pi.single 0
 1))) = FM fun r => if Fl r.1 + m = 26 then (G5 r.1 : ℚ) else 0:=by
 let al:=GR
 let st (v:Fin 50→ℚ) (o:Fin 50):ℚ:=∑ k:Fin 50,∑ s:Fin 7,if (HY k.1 s.1&&(Fw k.1 s.1).beq o.1)=
  true then v k else 0
 rw[FM,Gt Fd FV (fun j hj=>by
  rcases G9 j with ⟨s,rfl⟩;change (d s.1 (0:Fin 7).1:ℚ)=0
  rw[DZ s 0,LO fun c:0=s=>ne_of_mem_erase hj (c▸rfl),Int.cast_zero])
  FP (fun r=>(al r).2.1) st
  (Gs Fd FV FP HY Fw (fun _ _ _ _=>mod_lt _ (by omega)) fun r=>by
    classical
    have ac:W 50 (fun m=>W 7 fun t=>!(HY m t) || (LV (DU t (L (HR m))) (-1)&&
     W 7 fun q=>beq (DT t (HO m q)) (HO (Fw m t) q)))=true:=rfl
    have J:∀ s:Fin 7,HY r.1 s.1=true→ DU s.1 (L (HR r.1))= -1∧DQ s*FP r=FP ⟨Fw r.1
     s.1,mod_lt _ (by omega)⟩:=fun s y=>by
     have h:=Gl ac r.2 s.2;simp only[y,Bool.not_true,Bool.false_or,Bool.and_eq_true,LW] at h
     refine⟨h.1,Gq fun q=> ?_⟩
     rw[(al _).1 q];change (DQ s).1.indexEquiv _=_;rw[DV,(al r).1 q]
     exact LB (G3 (A4 h.2 q.1 q.2))
    classical
    set u:=FP r;have Q:=Fb r.1 r.2
    rcases al r with ⟨_,_,V,aa⟩;refine(Gr Fd FV 0 (fun _=>rfl) u (fun s=>HY r.1 s.1=true)
     (fun s y=>⟨by rw[HC Q V s,(J s y).1];rfl,((Gd r s).mpr y).2⟩)
     fun n ab ag hm=> ?_).trans (HU fun s Y=>by rw[(J s (mem_filter.mp Y).2).2])
    rcases (FH ab) with ⟨S,a4⟩;have T:1≤p n 0:= by
     have :0≤p n 0:= by simp only[p,d,LM ((Gb n).mp S),L];omega
     omega
    set F:=I6 I (u.1.indexEquiv n);set D:=u*ofIdx _ n;have a0:D=ofIdx _ F*u:= by
     dsimp only[D,F];rw[EC,← KQ]
    have a5:I.root (D.1.indexEquiv 62)=
     I.root ⟨HR r.1,by omega⟩+(p n 0:ℚ)•I.root F:= by
     rw[a0,← G1];change I.reflection F (u.1.weightMap _)=_
     rw[G1,reflection_apply];change _-Aa _ _•_=_
     rw[AE,← GM u n,map_neg,← G1,GN,← H3,G1,V,neg_smul,sub_neg_eq_add]
    by_cases O:F.1<63
    · have hq:∀ q:Fin 7,p (D.1.indexEquiv 62) q=L (HR r.1) q.1+p n 0*L F.1
       q.1:=fun q=>Gk<|by
        have c:=congrFun a5 q;change (p _ q:ℚ)=(d (HR r.1) q.1:ℚ)+p n
         0*d F.1 q.1 at c
        simp only[d,Q,O,↓reduceIte] at c;push_cast;exact c
      have E:(D.1.indexEquiv 62).1<63:=(Gb _).mp<|(GZ Z _).mpr fun j=>by
        rcases G9 j with ⟨q,rfl⟩;rw[GO,hq]
        exact add_nonneg (Int.natCast_nonneg _) (mul_nonneg (by omega) (Int.natCast_nonneg _))
      have aj:HP (L (D.1.indexEquiv 62).1)=HP (L (HR r.1))+p n 0*HP (L
       F.1):= by
       simp only[← Gp,mul_sum,← M7]
       exact HU fun q _=>by simpa[p,d,E] using hq q
      have ai:=FC D E rfl;rcases HB hm with ⟨ad,a6⟩
      have ah:(G6 D).card≤10:=Gj▸card_le_card a6;have af:=HQ Q;have a1:=HQ O;have ae:=HQ E
      have ak:=G3 (A4 (rfl:W 50 (fun m=>beq (Fl m+(HP (L (HR
       m))).toNat) 27)=true) r.1 r.2)
      have hp:p n 0*HP (L F.1)=1:= by
       have :=one_le_mul_of_one_le_of_one_le T a1;have :=a4.trans aa;omega
      have a3:HP (L F.1)=1:= by have :=mul_le_mul_of_nonneg_right T a1.le;omega
      refine⟨(FZ O).trans a3,fun s Y=>(Gd r s).mp ⟨?_,?_⟩⟩
      · have :=HC Q V s;rw[show I6 I (u⁻¹.1.indexEquiv (G s))=n by
         rw[← Y,KX,I7,GF]] at this;omega
      · rwa[show DQ s*u=D by rw[a0,Y];rfl]
    · exfalso;apply O;rw[← Gb,← Fc];intro hp
      rcases F7 Z D with ⟨a2,K,U,_,hK⟩
      rcases KV Z U K S (fun h=>(Fc Z _).mpr
       ((KX u n:D.1.indexEquiv n=_)▸by rwa[hK] at h) hp) with ⟨K',_,H⟩
      have :=KT Z a2 K';rw[← H,hK,G7,U] at this;omega) m]
 refine LS (fun u:Fin 50→ℚ=>∑ r,u r•single (FP r) 1) ?_
 have a9:W 50 (fun r=>LV (if r.beq 0 then 1 else 0) (if (Fl r).beq 26 then G5 r else 0))=
  true:=rfl
 have a8:W 50 (fun k=>W 7 fun s=>!HY k s || (Fl k).beq (Fl (Fw k s)+1))=true:=rfl
 let a6 o:=o.beq 0 || LV (G5 o) (Jx 50 fun k=>HP fun s=>cond (HY k s&&(Fw k s).beq o) (G5 k) 0)
 have a7:∀ o<50,a6 o=true:=fun o ho=>if h:o<25 then A4 (n:=25) rfl o h else
  Nat.sub_add_cancel (Nat.le_of_not_lt h) ▸ A4 (f:=fun q=>a6 (q+25)) (n:=25) rfl (o-25) (by omega)
 induction m with
 | zero =>
  funext r;have h:=LS (Int.cast (R:=ℚ)) (Fj (Hj a9 r.2));by_cases U:r=0
  · subst U;simpa[show Fl 0=26 from rfl] using h
  · have hn:=I1 fun e=>U (LB e);by_cases hl:Fl r.1=26
    · simpa[Pi.single_apply,U,hn,hl] using h
    · simp[U,hl]
 | succ m ih =>
  rw[iterate_succ_apply',ih];funext o;dsimp only[st]
  have hl:∀(k:Fin 50) (s:Fin 7),HY k.1 s.1=true→(Fw k.1 s.1).beq o.1=true→ Fl k.1=Fl o.1+1:=fun
   k s y H=>by
   have :=Gl a8 k.2 s.2;simpa[y,G3 H] using this
  split_ifs with h
  · have hn:o.1≠0:=fun e=>by rw[show o=0 from LB e] at h;change 26+(m+1)=26 at h;omega
    have Y:=Fj<|by simpa[a6,I1 hn] using a7 o.1 o.2
    rw[LS (Int.cast (R:=ℚ)) Y,Ft];push_cast;refine HU fun k _=> ?_;rw[← Gp];push_cast
    exact HU fun s _=>by
     by_cases J:(HY k.1 s.1&&(Fw k.1 s.1).beq o.1)=true
     · rcases G2 J with ⟨y,H⟩;simp[y,G3 H,show Fl k.1+m=26 by have :=hl k s y H;omega]
     · simp[GD J]
  · exact sum_eq_zero fun k _=>sum_eq_zero fun s _=>by
     by_cases J:(HY k.1 s.1&&(Fw k.1 s.1).beq o.1)=true
     · rcases G2 J with ⟨y,H⟩;simp[y,H,show Fl k.1+m≠26 by have :=hl k s y H;omega]
     · simp[GD J]
private theorem HF (v : Fin 50 → ℚ) : I9 Z BS (FM v) = ∑ r : Fin 50, if HZ r.1 =
 true then v r • single (Dm (FW r)) 1 else 0:=by
 classical
 let H:=GR
 have E:W 50 (fun r=>A7 ((HO r 0+1).ble 63) (HZ r)&&(!(HZ r) || W 7 fun s=>LV (HP fun
  t=>FQ 6 t*DU s (d (HO r t))) (2*Dr (Hc r) s)))=true:=rfl
 simp only[FM,MA,M9,GJ];refine HU fun r _=> ?_
 rcases G2 (Hj E r.2) with ⟨F,y⟩;have o:A1 Z BS (FP r)↔HZ r.1=true:= by
  rw[← A8 F,Nat.ble_eq,show HO r.1 0+1≤63↔Z.IsPos ((FP r).1.indexEquiv (G 0))
   by
   rw[Gb,(H r).1];rfl]
  exact⟨fun h=>h (Da 0) (mem_erase.mpr ⟨GC.not.mpr (mt (LS Fin.val) (by omega)),
   mem_univ _⟩),fun h j D=>if e:j=Da 0 then e▸h else (H r).2.1 j (mem_erase.mpr ⟨e,D⟩)⟩
 by_cases g:HZ r.1=true
 · rw[LM (o.mpr g),LM g];refine LS (fun w=>v r•single w 1) ?_
   simp only[g,Bool.not_true,Bool.false_or] at y
   refine He (H2.mp (o.mpr g)) (Du _).1 fun s=> ?_
   rw[(Du (FW r)).2.2 s,Hb,show HN=∑ t,((2:ℚ)⁻¹*HX 6 t)•I.root (
    G t) from
     funext fun q=>by simp[HN,FK,Pi.single_apply]]
   simp only[MA,M9,G1,(H r).1,LinearMap.sum_apply,LN,MD,
    show ∀ t,Aa (I.root (GQ r t)) (I.coroot (G s))=DU
    s.1 (d (HO r.1 t.1)) from fun t=>(Ae _ _).trans (LS Int.cast (
    CQ s _)),MI,← mul_sum]
   have n:=LS (Int.cast (R:=ℚ)) (Fj (Hj y s.2));rw[← Gp] at n;push_cast at n
   change 2⁻¹*∑ t:Fin 7,(FQ 6 t.1:ℚ)*_=(Dr (Hc r.1) s.1:ℚ);rw[n];ring
 · rw[LO (mt o.mp g),LO g,MG]
private theorem HG : I9 Z BS ([FV, I.root' 61, I.root'
 60].foldr (Ju Z (weylLength Z Dh)) (single Dh 1)) = ∑ k : Fin 25, (-1 :
 ℚ)^k.1 • I9 Z BS ((KD Z FV^(k.1 + 2)) (single HT 1)):=by
 classical
 let a3:=Dk;let a2:=Di;let a0:=I.weylGroup
 let a1:=KJ Z
 have r:∀(s:Fin 7) (a c:Fin 126),HV s a=c→ IF (P:=I) (Da s).1 (
  I.root' a)=I.root' c:=fun s a c e=>LinearMap.ext fun y=>by
   have :=LS (fun x=>Aa x y) (e▸DS s a)
   change Aa (DP a) y-Aa (DP a) (DP ⟨s.1,by omega⟩)*
    Aa (DP ⟨s.1,by omega⟩) y=Aa (DP c) y
   simpa only[map_sub,M9,M4,LN,MD] using
    this.symm
 set g:=I.root' 61;set n:=I.root' 60
 have U:IF _ (Da 0).1 FV=g:=Ff.symm▸r 0 62 61 rfl
 have S:IF _ (Da 2).1 g=n:=r 2 61 60 rfl;have O:g (I.coroot (Da 2).1)=1:=
  (Ae 61 2).trans (by exact_mod_cast CQ 2 (d 61))
 have E:Da 0≠v:=GC.not.mpr (mt (LS Fin.val) (by omega))
 have o:Da 2≠v:=GC.not.mpr (mt (LS Fin.val) (by omega))
 let H (a c e:ℕ):=(KD Z FV^a) ((KD Z g^c) ((KD Z n^e) (single
  Dh 1)))
 have V:∀ a c e,24<a+c+e→H a c e=0:=fun a c e h=>by
  have h3:∀ u∈((KD Z n^e) (single Dh 1)).support,weylLength Z u+e≤24:= by
   simpa using a1 n e 0 24 fun u t=>by rw[mem_singleton.mp (support_single_subset t),a3]
  have h1:=a1 FV a (e+c) 24 (a1 g c e 24 h3)
  by_contra Y;rcases support_nonempty_iff.2 Y with ⟨u,t⟩;have :=h1 u t;omega
 let G (a c e:ℕ):=(-1:ℚ)^(a+c+e)•H a c e
 have hg (F:ℕ→ℕ→ a0→₀ℚ) (h0:∀ a c,24<a+c→F a c=0):(range 25).sum (fun a=>(range 25).sum (F a))=(
  range 25).sum fun k=>(range (k+1)).sum fun a=>F a (k-a):= by
  simp_rw[sum_sigma']
  refine(sum_subset (filter_subset (fun x:Σ _ :ℕ,ℕ=>x.1+x.2<25) _) fun x _ h=>h0 x.1 x.2 (by
   simp_all;omega)).symm.trans<|sum_bij' (fun x _=>⟨x.1+x.2,x.1⟩) (fun y _=>⟨y.2,y.1-y.2⟩)
    (fun _ h=>by simp_all) (fun _ h=>by simp_all;omega)
    (fun _ h=>by simp_all) (fun _ h=>by simp_all) fun _ h=>by simp_all
 rw[a3,show [FV,g,n].foldr (Ju Z 24) (single Dh 1)=(range 25).sum fun k=>
  (-1:ℚ)^k•(range (k+1)).sum fun a=>(range (k+1-a)).sum fun c=>H a c (k-a-c) by
  simp only[foldr_cons,List.foldr_nil,Ju,MA,M9,smul_sum,MC,←MU,← MO]
  refine(HU fun a _=>hg (G a) fun c e h=>by simp[G,V a c e (by omega)]).trans <|
   (hg (fun a m=>(range (m+1)).sum fun c=>G a c (m-c)) fun a m h=>
   sum_eq_zero fun c q=>by rw[mem_range] at q;simp[G,V a c (m-c) (by omega)]).trans <|
   HU fun k _=>HU fun a D=>by
     rw[mem_range] at D;rw[show k-a+1=k+1-a by omega]
     exact HU fun c q=>by
      rw[mem_range] at q;simp only[G,show a+c+(k-a-c)=k by omega],
  map_sum,← sum_univ_eq_sum_range]
 refine HU fun ⟨k,_⟩ _=> ?_;rw[M9];congr 1
 have J:IJ Z (Da 0) (IJ Z (Da 2) (single Dh 1))=single
  HT 1:= by
  have K:Z.IsPos ((Dh*ofIdx _ (Da 2).1).1.indexEquiv (Da 0).1):= by
   have h0 (u:a0):(u*ofIdx _ (Da 2).1).1.indexEquiv (Da 0).1=u.1.indexEquiv (
    I.reflectionPerm (Da 2).1 (Da 0).1):=rfl
   rw[h0]
   exact H1 a2 (Gh Z (Da 2) (Hy Z (Da 0)) fun c=>nomatch LS
    Fin.val c) (by rw[H5 Z (Da 2) _ _ o.symm,v,GO];rfl)
  rw[GI,LM (a2 _ o),GI,LM K];exact LS (single · 1) (rfl:_=HT)
 have T:Da 0∈BS:=mem_erase.mpr ⟨E,mem_univ _⟩
 have Q:Da 2∈BS:=mem_erase.mpr ⟨o,mem_univ _⟩
 conv_rhs=>rw[← J,KI,U,show FV (I.coroot _)=1
  from rfl,MF,MB,IA Z T,MR,MA,
  M6]
 simp only[show k+2-1=k+1 from rfl,Nat.sub_self,range_zero,sum_empty,KI,show
  FV (I.coroot (Da 2).1)=0 from rfl,zero_smul,add_zero,show IF (P:=
  I) (Da 2).1 FV=FV by
    ext;simp[IF,show FV (I.coroot (Da 2).1)=0 from rfl],
    IA Z Q,S,O,one_smul,map_add,
  zero_add,map_sum]
 exact HU fun a D=>HU fun c q=>by
  rw[mem_range] at D q;rw[show k+1-a-1-c=k-a-c by omega]
private def GB (r : ℕ) : ℤ:=cond (HZ r&&(Fl r).ble 24) (cond (((24-Fl r)%2).beq 0) (G5 r)
 (-G5 r)) 0
private def HH (a : ℕ) : Bool:=W 14 fun m=>LV (Jx 50 fun r=>cond ((Hc r).beq (m+a)) (
 GB r) 0) (DW (m+a))
private theorem HI {m : ℕ} (q : m < 56) : Jx 50 (fun r => cond ((Hc r).beq m) (GB r) 0) =
 DW m:=by
 have g (a) (h:HH a=true) (e:a≤m) (o:m<a+14):=
  Fj (by simpa[Nat.sub_add_cancel e] using A4 (n:=14) h (m-a) (by omega))
 by_cases e:m<14;· exact g 0 rfl (by omega) e
 by_cases o:m<28;· exact g 14 rfl (by omega) o
 by_cases s:m<42;· exact g 28 rfl (by omega) s
 exact g 42 rfl (by omega) q
private theorem HJ : AC Z v \ inversionSet Z Dh = {62, 61, 60}:=by
 classical
   have J:W 3 (fun a=>LV (L (62-a) 6) 1&&Li 0 (HP fun q=>HP fun s=>L (62-a)
    s*d (HW Fo s) q))=true:=rfl
   have E:inversionSet Z Dh⊆AC Z v:=fun i h=>
    let ⟨hp,hn⟩:=(FH h);mem_filter.mpr ⟨mem_univ _,hp,(EA i hp).resolve_left (
     hn∘H1 Di hp)⟩
   refine(eq_of_subset_of_card_le (fun g F=> ?_) ?_).symm
   · obtain ⟨a,K,H⟩:∃ a<3,g.1=62-a:= by
      rcases mem_insert.mp F with rfl | h
      · exact⟨0,by omega,rfl⟩
      rcases mem_insert.mp h with rfl | h
      · exact⟨1,by omega,rfl⟩
      exact⟨2,by omega,LS Fin.val (mem_singleton.mp h)⟩
     have n:g.1<63:= by omega
     have e:=H▸Hj J K;simp only[Bool.and_eq_true,LW,Lj] at e
     refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(Gb g).mpr n,by
      change Z.toWeightBasisInt.repr _ (Da 6)=1
      rw[GO,p,d,LM n];exact e.1⟩,
      fun t=>(FH t).2 ((Gb _).mpr ?_)⟩
     have r:∀ q,p (Dh.1.indexEquiv g) q=HP fun s=>L g.1 s*d (HW Fo s) q:=
      fun q=>(H4 Dh _ Gv g q).trans (by simp only[d,LM n])
     have D:∀ j:Fin 126,(∀ q,p j q=HP fun s=>L g.1 s*d (HW Fo s) q)→j.1<63:=
      fun j h=>by
      by_contra o;have y:0<∑ q,p j q:= by
       rw[← Gp] at e;exact lt_of_lt_of_eq e.2 (HU fun q _=>(h q).symm)
      simp only[p,d,LO o,Finset.sum_neg_distrib,Gp] at y
      have :=HQ (k:=j.1-63) (by omega);omega
     exact D _ r
   · rw[card_sdiff_of_subset E,Aw,show (inversionSet Z Dh).card=24 from
      Dk];simp[Fin.ext_iff]
private theorem Ez :
 let Tlist : List (Dual ℚ (Fin 7 → ℚ)) :=
  (AC Z v).toList.map I.root'
 K3 (matherClass Z v Dh) =
  I9 Z BS (Tlist.foldr (fun χ acc => acc + KD Z χ acc)
   (B9 DW)) := by
 classical
 intro T
 have D:∀ [d:DecidableEq Z.support] x,I9 Z (@erase _ d univ v) x=I9
  Z BS x:=fun x=>LS (I9 Z · x) (by ext;simp[BS])
 rw[AD Z EA Di,@D (Classical.decEq _),@D
  (Classical.decEq _)]
 refine LS (fun z=>I9 Z BS (T.foldr _ z)) ?_
 have H:∀ [d:DecidableEq (Fin 126)],(@SDiff.sdiff _ (@Finset.instSDiff _ d) (AC Z
  v) (inversionSet Z Dh)).toList.Perm [62,61,60]:= by
  intro d;exact(List.perm_ext_iff_of_nodup (nodup_toList _) (by simp[Fin.ext_iff])).mpr fun i=>by
    have h:=Finset.ext_iff.1 HJ i;simp only[mem_sdiff,mem_insert,mem_singleton] at h
    rw[mem_toList,@mem_sdiff _ d,h];simp
 have hf (K:List (Fin 126)) (hK:K.Perm [62,61,60]):(K.map I.root').foldr (Ju
  Z (weylLength Z Dh)) (single Dh 1)=[FV,I.root' 61,
  I.root' 60].foldr (Ju Z (weylLength Z Dh)) (single Dh 1):= by
  rw[Ff];refine @List.Perm.foldr_eq _ _ _ _ _ ⟨fun t s a=> ?_⟩ (hK.map I.root') _
  simp only[Ju,MA,M9,smul_sum];rw[sum_comm];exact HU fun m _=>HU fun n _=>by
   rw[smul_comm,show (KD Z t^n) ((KD Z s^m) a)=_ from
   LI (KG Z t s n m) a];rfl
 rw[hf _ (@H (Classical.decEq _)),HG]
 have q:∀ z,I9 Z BS (I9 Z Fd z)=I9 Z BS z:=Fm (f:=
  I9 Z BS ∘ₗ I9 Z Fd) (g:=I9 Z BS) fun u=>by
    rw[LinearMap.comp_apply,GJ];by_cases h:A1 Z Fd u
    · rw[LM h]
    · rw[LO h,map_zero,GJ,LO fun g=>h fun j F=>g j (erase_subset _ _ F)]
 have E:∀ k:Fin 25,I9 Z BS ((KD Z FV^(k.1+2)) (single HT 1))=∑ r:Fin
  50,if HZ r.1=true then (if Fl r.1+k.1=24 then (G5 r.1:ℚ) else 0)•single (Dm (FW r)) 1
  else 0:=fun k=>by
  rw[← q,show single HT (1:ℚ)=FM (Pi.single 0 1) by
    rw[FM,sum_eq_single 0 (fun _ _ e=>by simp[e]) (by simp),
     Pi.single_eq_same,one_smul];rfl,
   HE (k.1+2),
   HF]
  exact HU fun r _=>by
   simp[show (Fl r.1+(k.1+2)=26)↔Fl r.1+k.1=24 by omega]
 simp_rw[E,smul_sum];rw[sum_comm];let cf (m r:ℕ):ℤ:=cond ((Hc r).beq m) (GB r) 0
 refine(HU fun r _=>(?_ :_=∑ m:Fin 56,(cf m.1 r.1:ℚ)•single (Dm m) (1:ℚ))).trans ?_
 · trans (GB r.1:ℚ)•single (Dm (FW r)) (1:ℚ)
   · unfold GB;by_cases o:HZ r.1=true
     · by_cases y:Fl r.1≤24
       · rw[show (HZ r.1&&(Fl r.1).ble 24)=true from Bool.and_eq_true_iff.2 ⟨o,Nat.ble_eq.mpr
          y⟩,cond_true,
          sum_eq_single ⟨24-Fl r.1,by omega⟩
           (fun k _ e=>by rw[LM o,LO fun c=>e (LB (by dsimp;omega)),
            zero_smul,MG]) (by simp)]
         simp only[o,↓reduceIte,show Fl r.1+(24-Fl r.1)=24 by omega,
          MC];congr 1
         rw[neg_one_pow_eq_pow_mod_two];rcases LP (24-Fl r.1) with h |
          h<;>rw[h]<;>simp[show beq 1 0=false from rfl]
       · simp[o,GD (y∘Nat.ble_eq.mp),
          show ∀ k:Fin 25,Fl r.1+k.1≠24 by omega]
     · simp[GD o]
   · rw[eq_comm,sum_eq_single (FW r) (fun m _ e=>by
      simp[cf,I1 fun c:Hc r.1=m.1=>e (LB c.symm)]) (by simp)];simp[cf,FW]
 · rw[sum_comm];exact HU fun m _=>by
    change _=(DW m.1:ℚ)•_;rw[← sum_smul,← HI m.2,Ft,Int.cast_sum]
end E7RootSystem
section WeightAlgebra
open Finset
variable {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
variable {P : RootPairing ι ℚ M N} [P.IsCrystallographic] [P.IsReduced]
private def KM (b : P.Base) : Subalgebra ℚ (End ℚ (P.weylGroup →₀
 ℚ)) :=Algebra.adjoin ℚ (Set.range (KD b))
private theorem KN (b : P.Base) (x y : KM b) : x * y = y * x:=by
 rcases x with ⟨fx,hfx⟩;rcases y with ⟨fy,hfy⟩;apply LD;change fx*fy=fy*fx
 refine Algebra.adjoin_induction (hx:=hfx)
  (fun f hf=> ?_) (fun q=>(Algebra.commutes q fy))
  (fun f₁ f₂ _ _ h₁ h₂=>by rw[add_mul,MN,h₁,h₂])
  (fun f₁ f₂ _ _ h₁ h₂=>by rw[MI,h₂,← MI,h₁,MI])
 rcases hf with ⟨χ₁,rfl⟩
 refine Algebra.adjoin_induction (hx:=hfy)
  (fun g hg=>by rcases hg with ⟨χ₂,rfl⟩;exact KF b χ₁ χ₂)
  (fun q=>(Algebra.commutes q (KD b χ₁)).symm)
  (fun g₁ g₂ _ _ h₁ h₂=>by rw[MN,add_mul,h₁,h₂])
  (fun g₁ g₂ _ _ h₁ h₂=>by rw[← MI,h₁,MI,h₂,← MI])
private noncomputable instance instCommRingWeightSubalg (b : P.Base) : CommRing (KM b) :=
 { (inferInstance : Ring (KM b)) with mul_comm := KN b }
private def KC (b : P.Base) : Dual ℚ N →ₗ[ℚ] KM b where
 toFun χ := ⟨KD b χ, Algebra.subset_adjoin ⟨χ, rfl⟩⟩
 map_add' χ₁ χ₂ := LD (Finsupp.lhom_ext' fun u => ext_ring (by
   simp [KD, add_smul, M7]))
 map_smul' q χ := LD (Finsupp.lhom_ext' fun u => ext_ring (by
   simp [KD, mul_smul, M8]))
private def o {R : Type*} [CommRing R] : List R → ℕ → R
 | _, 0 => 1
 | [],_+1 => 0
 | x :: xs,k+1=>o xs (k+1)+x*o xs k
private def ID {R : Type*} [CommRing R] (L : List R) (j : ℕ) : R:=
 (L.map (fun x=>x^j)).sum
private theorem F2 {R : Type*} [CommRing R] : ∀ (L : List R) (k : ℕ), L.length <
 k → o L k = 0
 | [], k + 1, _ => rfl
 | _ :: xs, k + 1, hk => by
   simp only[length_cons] at hk
   simp only[o,F2 xs (k+1) (by omega),
     F2 xs k (by omega),MM,MQ]
private theorem F4 {R : Type*} [CommRing R] {L₁ L₂ : List R} (hp : L₁.Perm L₂) : ∀ k : ℕ,
 o L₁ k = o L₂ k:=by
 induction hp with
 | nil => intro _;rfl
 | cons x _ ih => intro k;cases k with | zero=>rfl | succ k=>simp only[o,ih]
 | swap x y xs =>
   intro k;cases k with
   | zero => rfl
   | succ k => cases k with
     | zero => simp only[o];ring1
     | succ k => simp only[o];ring1
 | trans _ _ ih₁ ih₂ => intro k;exact(ih₁ k).trans (ih₂ k)
private theorem IE {R : Type*} [CommRing R] {L₁ L₂ : List R} (hp : L₁.Perm L₂) (j : ℕ) :
 ID L₁ j = ID L₂ j :=
 (hp.map (fun x => x ^ j)).sum_eq
private theorem F9 {R : Type*} [CommRing R] (L : List R) : ∀ (N : ℕ),
 L.length < N → L.foldr (fun x a => a + x * a) (1 : R) = ∑ k ∈ range N, o L k:=by
 induction L with
 | nil =>
   intro N hN;rcases N with _ | N;· omega
   rw[sum_range_succ'];simp[o]
 | cons x xs ih =>
   intro N hN;rcases N with _ | N;· omega
   simp only[length_cons] at hN
   simp only[foldr_cons,ih N (by omega)]
   have h1:∑ k∈range (N+1),o (x :: xs) k =
       (1:R)+∑ k∈range N,(o xs (k+1)+x*o xs k):= by
     rw[sum_range_succ'];simp only[o,MP]
   rw[h1,M7,← Finset.mul_sum]
   have h2:(1:R)+∑ k∈range N,o xs (k+1) =
       ∑ k∈range N,o xs k:= by
     have hs1:=sum_range_succ' (fun k=>o xs k) N
     have hs2:=sum_range_succ (fun k=>o xs k) N
     rw[F2 xs N (by omega),MQ] at hs2
     simp only[o] at hs1;rw[← hs2,hs1,MP]
   rw[← MO,h2]
private theorem FA (b : P.Base) (L : List (Dual ℚ N)) (K : ℕ)
 (hK : L.length < K) (z : P.weylGroup →₀ ℚ) : L.foldr (fun χ acc => acc + KD b χ acc) z = ∑
 k ∈ range K, (o (L.map (KC b)) k).1 z:=by
 have h1:∀ Q:List (Dual ℚ N),
     Q.foldr (fun χ acc=>acc+KD b χ acc) z =
       ((Q.map (KC b)).foldr (fun x a=>a+x*a) (1:KM b)).1 z:= by
   intro Q;induction Q with
   | nil => rfl
   | cons χ χs ih => change _+KD b χ _=_;rw[ih];rfl
 rw[h1,F9 (L.map (KC b)) K (by simpa using hK)]
 induction (range K) using Finset.induction_on with
 | empty => rfl
 | insert a t ha ih => rw[sum_insert ha,sum_insert ha,← ih];rfl
private theorem F3 {R : Type*} [CommRing R] (L : List R) : ∀ (k : ℕ), 1 ≤ k → (k : R) *
 o L k = ∑ j ∈ range k, (-1 : R) ^ j * (ID L (j + 1) * o L (k - 1 - j)):=by
 induction L with
 | nil =>
   intro k hk;rcases k with _ | k;· omega
   simp[o,ID]
 | cons x xs ih =>
   intro k hk;rcases k with _ | m;· omega
   have hpow:∀ j:ℕ,ID (x :: xs) (j+1)=x^(j+1)+ID xs (j+1):=
     fun _=>rfl
   have helem:∀ j:ℕ,j<m →
       o (x :: xs) (m-j)=o xs (m-j)+x*o xs (m-1-j):=fun j hj=>
         by
     rcases hmj:m-j with _ | t;· omega
     have ht:m-1-j=t:= by omega
     rw[ht];rfl
   rcases m with _ | n
   · have he1:∀ M:List R,o M 1=M.sum:=fun M=>by
       induction M with
       | nil => rfl
       | cons a as iha => simp[o,iha,MP]
     simp[o,ID,he1,MP]
   · rw[M6]
     simp only[Nat.add_sub_cancel,Nat.sub_self,o,hpow]
     have hsplit:∑ j∈range (n+1),(-1:R)^j *((x^(j+1)+ID xs (j+1))*o (x :: xs) (n+1-j)) =
      (∑ j∈range (n+1),(-1:R)^j*(ID xs (j+1)*o xs (n+1-j))) +x*(∑ j∈range (n+1),
      (-1:R)^j*(ID xs (j+1)*o xs (n-j))) +(∑ j∈range (n+1),((-1:R)^j*(x^(j+1)*o xs
      (n+1-j)) -
            (-1:R)^(j+1)*(x^(j+2)*o xs (n-j)))):= by
       rw[Finset.mul_sum,← M7,← M7]
       refine V rfl fun j hj=> ?_
       have hjl:j<n+1:=LL.1 hj;have he:=helem j hjl;simp only[Nat.add_sub_cancel] at he
       rw[he,pow_succ,pow_succ x (j+1)];ring1
     rw[hsplit]
     have htel:∑ j∈range (n+1),((-1:R)^j*(x^(j+1)*o xs (n+1-j)) -
      (-1:R)^(j+1)*(x^(j+2)*o xs (n-j))) =
         x*o xs (n+1)-(-1:R)^(n+1)*x^(n+2):= by
       let g:ℕ→R:=fun j=>(-1:R)^j*(x^(j+1)*o xs (n+1-j))
       have hg:∀ j∈range (n+1),(-1:R)^j*(x^(j+1)*o xs (n+1-j)) -
           (-1:R)^(j+1)*(x^(j+2)*o xs (n-j))=g j-g (j+1):= by
         intro j hj;have :=LL.1 hj
         simp only[g,show n+1-(j+1)=n-j by omega]
       rw[V rfl hg,sum_range_sub' g (n+1)];simp[g,o]
     have ih1:=ih (n+2) (by omega)
     have ih2:=ih (n+1) (by omega)
     simp only[Nat.add_sub_cancel] at ih1 ih2
     rw[M6,show n+2-1-(n+1)=0 by omega] at ih1
     simp only[o] at ih1;rw[MK] at ih1;rw[htel,← ih2]
     have hlin :(↑(n+2):R)*o xs (n+2) =(∑ j∈range (n+1),(-1:R)^j*(ID xs (j+1)*o xs
      (n+1-j))) +(-1:R)^(n+1)*ID xs (n+2):=ih1
     push_cast at hlin ⊢;linear_combination hlin
end WeightAlgebra
section E7Cohomology
open Finset
private def D : Type := KM Z
private noncomputable instance : CommRing D := instCommRingWeightSubalg Z
private noncomputable instance : Algebra ℚ D :=
 (inferInstance : Algebra ℚ (KM Z))
private noncomputable instance : Module ℚ D := Algebra.toModule
private def C2 : Dual ℚ (Fin 7 → ℚ) →ₗ[ℚ] D := KC Z
private def T (w : ℕ → ℤ) : Dual ℚ (Fin 7 → ℚ) where
 toFun y := ∑ s : Fin 7, (w s.1 : ℚ) * y s
 map_add' y₁ y₂ := by simp only [Pi.add_apply, MN, M7]
 map_smul' q y:=by
   simp only[Pi.smul_apply,MD,RingHom.id_apply,Finset.mul_sum]
   exact V rfl fun _ _=>by ring1
private theorem y (w : ℕ → ℤ) (s : Fin 7) : T w (I.coroot (G
 s)) = (w s.1 : ℚ):=by
 change ∑ t:Fin 7,(w t.1:ℚ)*I.root (G s) t=_
 simp[DX,Pi.single_apply]
private theorem Az {χ₁ χ₂ : Dual ℚ (Fin 7 → ℚ)} (h : ∀ s : Fin 7, χ₁
 (I.coroot (G s)) = χ₂ (I.coroot (G s))) : χ₁ = χ₂:=by
 apply LinearMap.ext;intro y
 rw[show y=∑ s:Fin 7,y s•I.coroot (G s) by
  ext q;change y q=∑ s:Fin 7,y s*I.root (G s) q
  simp[DX,Pi.single_apply],map_sum,map_sum]
 exact V rfl fun s _=>by rw[M9,M9,h s]
private theorem B0 (w : ℕ → ℤ) (s : Fin 7) : IF I (G s)
 (T w) = T (fun c => w c - w s.1 * Ap s.1 c):=by
 refine Az fun c=> ?_
 rw[y];unfold IF
 change T w (I.coroot (G c)) - T w (I.coroot
  (G s)) *I.toLinearMap (I.root (G s))
  (I.coroot (G c))=_
 simp only[y,DY,Ao];push_cast;ring1
private theorem Ay (w₁ w₂ : ℕ → ℤ) : T (fun s => w₁ s + w₂ s) = T w₁ + T w₂
 :=
 Az fun s => by simp [y]
private theorem B2 (w₁ w₂ : ℕ → ℤ) : T (fun s => w₁ s - w₂ s) = T w₁ - T w₂
 :=
 Az fun s => by simp [y]
private theorem B1 (c : ℤ) (w : ℕ → ℤ) : T (fun s => c * w s) = (c : ℚ) • T w :=
 Az fun s => by simp [y]
private theorem B3 : T (fun _ => 0) = 0 :=
 Az fun s => by simp [y]
private theorem C1 : Bz = T (fun s => if beq s 6 then 1 else 0) :=
 Az fun s => by
  rw[y,C0,show p (G s) 6=d s.1 (6:Fin 7).1 from rfl,
   DZ s 6]
  by_cases hs:s=6
  · subst hs;simp only[↓reduceIte];norm_num
  · rw[LO (Ne.symm hs)]
    have hne:beq s.1 6=false:=I1 fun e=>hs (LB e)
    simp[hne]
private theorem DO (k : Fin 63) : I.root' ⟨k.1, by omega⟩ = T (fun s
 => DU s (L k.1)) :=
 Az fun s => by
  rw[y]
  change Aa (DP ⟨k.1,by omega⟩) (DP (G s))=_
  rw[Ae];have hp:=CQ s (L k.1)
  have hr:(fun q:Fin 7=>L k.1 q.1)=p ⟨k.1,by omega⟩:=
   funext fun q=>by simp[p,d,k.2]
  rw[hr] at hp;exact_mod_cast hp
section
open U (b l)
private def Au : U ℕ:=b (b (b (b (b (l 6) (l 50)) (b (l 36) (l 60))) (b (b
 (l 25) (l 56)) (l 45))) (b (b (b (l 13) (l 53)) (b (l 41) (l 62))) (b (b (l 31) (l
 58)) (l 47)))) (b (b (b (b (l 7) (l 52)) (b (l 38) (l 61))) (b (b (l 26) (l 57)) (l
 46))) (b (b (b (l 19) (l 55)) (l 42)) (b (b (l 33) (l 59)) (l 49))))
end
private theorem Av (m : ℕ) (hm : m < 27) : Au.z m < 63:=by
 have hb:W 27 (fun m=>ble (Au.z m+1) 63)=true:=rfl
 exact LF.1 (A4 hb m hm)
private def Aq (m : Fin 27) : Fin 126 :=
 ⟨Au.z m.1, Nat.lt_trans (Av m.1 m.2) (by omega)⟩
private def As : List (Fin 126) := (finRange 27).map Aq
private theorem Ar : Injective Aq:=by
 have hb:W 27 (fun a=>W 27 (fun c=>
  !(beq (Au.z a) (Au.z c)) || beq a c))=true:=rfl
 intro a c h;have hv:Au.z a.1=Au.z c.1:=LS Fin.val h
 exact LB (by simpa[hv] using A4 (A4 hb a.1 a.2) c.1 c.2)
private theorem At : (AC Z v).toList.Perm As:=by
 classical
 have hnod:As.Nodup:=(nodup_finRange 27).map Ar
 have hbm:W 63 (fun k=>A7 (LV (L k 6) 1) (A5 27 (fun m=>beq (Au.z m)
  k)))=true:=rfl
 have hset:As.toFinset=AC Z v:= by
   ext i;simp only[List.mem_toFinset,As,List.mem_map,List.mem_finRange,true_and,
     AC,LK,mem_univ,EB]
   change (∃ a:Fin 27,Aq a=i) ↔i.1<63∧Z.toWeightBasisInt.repr _ (Da 6)=1
   rw[Eh];simp only[p,d]
   by_cases hi:i.1<63
   · simp only[hi,↓reduceIte,true_and]
     have hc:=A8 (A4 hbm i.1 hi);constructor
     · rintro ⟨a,rfl⟩
       have hma:A5 27 (fun m=>beq (Au.z m) (Au.z a.1))=true:= by
         have h1:∀ n,a.1<n →
             A5 n (fun m=>beq (Au.z m) (Au.z a.1))=true:= by
           intro n;induction n with
           | zero => intro h;omega
           | succ n ih =>
             intro hn;unfold A5
             rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hl | rfl
             · simp[ih hl]
             · simp
         exact h1 27 a.2
       exact(LW _ _).mp (hc.trans hma)
     · intro h1
       rcases A6 (hc.symm.trans ((LW _ _).mpr h1)) with ⟨m,hm,heq⟩
       exact⟨⟨m,hm⟩,LB (Nat.beq_eq.mp heq)⟩
   · refine⟨?_,fun h=>absurd h.1 hi⟩
     rintro ⟨a,rfl⟩;exact absurd (Av a.1 a.2) hi
 let _ :DecidableEq (Fin 126):=instDecidableEqFin 126
 exact((List.perm_ext_iff_of_nodup (nodup_toList (AC Z v)) hnod).mpr
   fun a=>by rw[mem_toList,← hset,List.mem_toFinset])
private theorem Ax (j : Z.support) (hj : j ∈ BS) : ((As.map
 I.root').map (IF I j.1)).Perm (As.map
 I.root'):=by
 rcases mem_map.mp j.2 with ⟨s,_,hs⟩;change G s=j.1 at hs
 have hs6:s.1<6:= by
  have hne:s.1≠6:=fun e=>Finset.ne_of_mem_erase hj (LD (hs.symm.trans (LS G (LB e))))
  omega
 have hb:W 6 (fun s=>W 27 (fun m=>
  A5 27 (fun n=>beq (DT s (Au.z m)) (Au.z n)))) =
  true:=rfl
 have hfn:∀ m:Fin 27,∃ n:Fin 27,
  I.reflectionPerm (G s) (Aq m)=Aq n:=fun m=>by
  rcases A6 (A4 (A4 hb s.1 hs6) m.1 m.2) with ⟨n,hn,heq⟩
  refine⟨⟨n,hn⟩,LB ?_⟩;have h1:=LS Fin.val (DV s (Aq m))
  exact h1.trans (Nat.beq_eq.mp heq)
 choose σ hσ using hfn
 have hσ_inj:Injective σ:=fun a c hac=>
  Ar ((I.reflectionPerm (G s)).injective ((hσ a).trans ((LS
   Aq hac).trans (hσ c).symm)))
 have hσ_bij:Bijective σ:=(bijective_iff_injective_and_card σ).mpr ⟨hσ_inj,rfl⟩
 let eσ:Perm (Fin 27):=ofBijective σ hσ_bij
 have hrl:W 6 (fun s=>W 27 (fun m=>W 7 (fun c=>
  LV (DU c (L (Au.z m)) - DU s (L (Au.z m))*Ap s c)
   (DU c (L (DT s (Au.z m)))))))=true:=rfl
 have hrefl:∀ m:Fin 27,IF I j.1 (I.root' (Aq m)) =
   I.root' (Aq (eσ m)):=fun m=>by
  have h1:=DO ⟨Au.z m.1,Av m.1 m.2⟩
  have h2:=DO ⟨Au.z (eσ m).1,Av (eσ m).1 (eσ m).2⟩
  change I.root' (Aq m)=_ at h1
  change I.root' (Aq (eσ m))=_ at h2
  have hsp:Au.z (eσ m).1=DT s.1 (Au.z m.1):=
   (LS Fin.val (hσ m)).symm.trans (LS Fin.val (DV s (Aq m)))
  rw[show j.1=G s from hs.symm,h1,h2,B0]
  refine Az fun c=> ?_
  rw[y,y];dsimp only;rw[hsp]
  exact_mod_cast (LW _ _).mp (A4 (A4 (A4 hrl s.1 hs6) m.1 m.2) c.1
   c.2)
 rw[List.map_map,As,List.map_map,List.map_map]
 have heq:List.map ((IF I j.1 ∘ I.root') ∘ Aq) (finRange
  27) =
  ((finRange 27).map eσ).map (I.root' ∘ Aq):= by
  rw[List.map_map];exact List.map_congr_left fun m _=>hrefl m
 rw[heq];refine List.Perm.map _ ?_
 have hnod:((finRange 27).map eσ).Nodup:=(nodup_finRange 27).map eσ.injective
 refine(List.perm_ext_iff_of_nodup hnod (nodup_finRange 27)).mpr fun m=> ?_
 simp only[List.mem_map,List.mem_finRange,true_and,iff_true];exact⟨eσ.symm m,eσ.apply_symm_apply m⟩
private def Db : List D:=As.map (fun i=>C2 (I.root' i))
private def CA (k : ℕ) : D := ID Db k
private def Ag (k : ℕ) : D := o Db k
private def A : D := C2 Bz
private def E : D := (24 : ℚ)⁻¹ • CA 5
private def S : D := (504 : ℚ)⁻¹ • CA 9
private def BV (m s : ℕ) : ℤ:=
 3*DU s (L (Au.z m))-if beq s 6 then 2 else 0
private def BT (m : Fin 27) : D := C2 (T (BV m.1))
private theorem BW (m : Fin 27) : BT m = (3 : ℚ) • C2 (I.root' (Aq m)) -
 (2 : ℚ) • A:=by
 have hlt:=Av m.1 m.2
 have hd:T (BV m.1) =
  (3:ℚ)•I.root' (Aq m)-(2:ℚ)•Bz:= by
  rw[show I.root' (Aq m) =
   T (fun s=>DU s (L (Au.z m.1))) from
   DO ⟨Au.z m.1,hlt⟩,C1]
  refine Az fun s=> ?_
  simp only[y,M4,LN,MD,BV]
  rcases (show s.1=0∨s.1=1∨s.1=2∨s.1=3∨s.1=4∨s.1=5∨s.1=6
   by omega)
   with h | h | h | h | h | h | h<;>simp[h]
 unfold BT A;rw[hd,map_sub,M9,M9]
private def F (d : ℕ) : D := ∑ m : Fin 27, (BT m) ^ d
private theorem CF (k : ℕ) : CA k = ∑ m : Fin 27, (C2 (I.root' (Aq
 m))) ^ k:=by
 unfold CA ID Db As;rw[List.map_map,List.map_map,sum_univ_def];rfl
private theorem EI {α : Type*} (s : Finset α) (f : α → D) (a : D) : a * ∑ i ∈ s,
 f i = ∑ i ∈ s, a * f i:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert x t hx ih => rw[sum_insert hx,sum_insert hx,MN,ih]
private theorem El {α : Type*} (s : Finset α) (f : α → D) (a : D) : (∑ i ∈ s, f
 i) * a = ∑ i ∈ s, f i * a:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert x t hx ih => rw[sum_insert hx,sum_insert hx,add_mul,ih]
private theorem CG (d : ℕ) : ((3 : ℚ) ^ d) • CA d = ∑ k ∈ range (d + 1), ((d.choose k : ℚ)
 * (2 : ℚ) ^ (d - k)) • (A ^ (d - k) * F k):=by
 rw[CF,M8];simp_rw[Algebra.smul_def]
 have hterm:∀ m:Fin 27,algebraMap ℚ D ((3:ℚ)^d) *(C2 (I.root' (Aq m)))^d
  =∑ k∈range (d+1),((d.choose k:ℚ)*(2:ℚ)^(d-k)) •
   (A^(d-k)*(BT m)^k):=fun m=>by
  have h3:(3:ℚ)•C2 (I.root' (Aq m))=BT m+(2:ℚ)•A:= by
   rw[BW m,sub_add_cancel]
  have hp:(algebraMap ℚ D 3*C2 (I.root' (Aq m)))^d =
   (BT m+algebraMap ℚ D 2*A)^d:= by
   rw[← Algebra.smul_def,← Algebra.smul_def,h3]
  rw[mul_pow,← map_pow] at hp;rw[hp,add_pow]
  refine V rfl fun k _=> ?_
  rw[Algebra.smul_def,mul_pow,← map_pow,map_mul,map_natCast];ring1
 simp_rw[hterm];rw[Finset.sum_comm]
 refine V rfl fun k _=> ?_
 rw[← M8,Algebra.smul_def];exact LS (_* ·) (EI _ _ _).symm
section
open U (b l)
private def Dw : U ℕ:=b (b (b (b (l 71578695) (l 88171588)) (l 54801524)) (b (l
 71590212) (l 41169988))) (b (b (l 71579457) (l 54813716)) (b (l 105133124) (l 85406788)))
end
private def Dv (r s : ℕ) : ℤ:=(((Dw.z r >>> (4*s))%16:ℕ):ℤ)-4
private def w (g i : Fin 3) : D:=C2 (T (Dv (3*g.1+i.1)))
private theorem AT (g : Fin 3) : w g 0 + w g 1 + w g 2 = 0:=by
 have hb:W 3 (fun g=>W 7 (fun s=>
  LV (Dv (3*g) s+Dv (3*g+1) s+Dv (3*g+2) s) 0))=true:=rfl
 unfold w;rw[← MB,← MB,← Ay,← Ay]
 have hd:T (fun s=>Dv (3*g.1+0) s+Dv (3*g.1+1) s +
  Dv (3*g.1+2) s)=0:=Az fun s=>by
  rw[y,LinearMap.zero_apply]
  have h:=(LW _ _).mp (A4 (A4 hb g.1 g.2) s.1 s.2)
  simp only[MQ];exact_mod_cast h
 change C2 (T (fun s=>Dv (3*g.1+0) s+Dv (3*g.1+1) s +Dv (3*g.1+2) s))=0
 rw[hd,map_zero]
private theorem KB {R : Type*} [CommRing R] (a b c : R) (hs : a + b + c = 0) :
 let u := a * b + b * c + c * a;let w := a * b * c
 let tr : ℕ → R := fun k => a ^ k + b ^ k + c ^ k
 tr 0 = 3 ∧ tr 1 = 0 ∧ tr 2 = -2 * u ∧
  ∀ k : ℕ, tr (k + 3) = w * tr k - u * tr (k + 1):=by
 refine⟨by norm_num,by simpa using hs,?_,fun k=> ?_⟩
 · linear_combination (a+b+c)*hs
 · have ha:a^3=a*b*c-(a*b+b*c+c*a)*a:= by
    linear_combination a^2*hs
   have hb:b^3=a*b*c-(a*b+b*c+c*a)*b:= by
    linear_combination b^2*hs
   have hc:c^3=a*b*c-(a*b+b*c+c*a)*c:= by
    linear_combination c^2*hs
   dsimp only;simp only[MU,ha,hb,hc];ring1
private def AW (g : Fin 3) : D:=w g 0*w g 1+w g 1*w g
 2+w g 2*w g 0
private def AY (g : Fin 3) : D:=w g 0*w g 1*w g 2
private def s : ℕ → D
 | 0 => AW 0
 | 1 => AY 0
 | 2 => AW 1
 | 3 => AY 1
 | 4 => AW 2
 | 5 => AY 2
 | _ => 0
private def AV (g : Fin 3) (k : ℕ) : D:=(w g 0)^k+(w g
 1)^k+(w g 2)^k
private def AX (m s : ℕ) : ℤ:=Dv (3*(m/9)+(m%9)/3) s-Dv (3*((m/9+1)%3)+m%3) s
section
open U (b l)
private def AU : U ℕ := b (b (b (b (b (l 26) (l 19)) (b (l 5) (l 8))) (b (b
 (l 4) (l 17)) (l 20))) (b (b (b (l 9) (l 12)) (b (l 1) (l 14))) (b (b (l 24) (l
 13)) (l 23)))) (b (b (b (b (l 7) (l 21)) (b (l 0) (l 11))) (b (b (l 6) (l 10)) (l
 22))) (b (b (b (l 25) (l 15)) (l 2)) (b (b (l 3) (l 16)) (l 18))))
end
private theorem AZ : ∃ e : Fin 3 × Fin 3 × Fin 3 ≃ Fin 27, ∀ x, BT (e x) = w x.1 x.2.1
 - w ⟨(x.1.1 + 1) % 3, by omega⟩ x.2.2:=by
 have hb:W 27 (fun m=>ble (AU.z m+1) 27 &&
  W 27 (fun n=>!(beq (AU.z m) (AU.z n)) || beq m n) &&
  W 7 (fun s=>LV (AX m s) (BV (AU.z m) s)))=true:=rfl
 let f:Fin 3×Fin 3×Fin 3→Fin 27:=fun ⟨g,i,j⟩=>
  let m:=9*g.1+3*i.1+j.1
  ⟨AU.z m,LF.1 (LG.1 (LG.1
   (A4 hb m (by omega))).1).1⟩
 have hfi:Injective f:=fun ⟨g₁,i₁,j₁⟩ ⟨g₂,i₂,j₂⟩ h=>by
  have hm:9*g₁.1+3*i₁.1+j₁.1=9*g₂.1+3*i₂.1+j₂.1:= by
   have he:AU.z (9*g₁.1+3*i₁.1+j₁.1) =AU.z (9*g₂.1+3*i₂.1+j₂.1):=LS Fin.val h
   simpa[he] using A4 (LG.1 (LG.1
    (A4 hb (9*g₁.1+3*i₁.1+j₁.1) (by omega))).1).2
    (9*g₂.1+3*i₂.1+j₂.1) (by omega)
  ext<;>dsimp<;>omega
 refine⟨ofBijective f ((bijective_iff_injective_and_card f).mpr ⟨hfi,rfl⟩),?_⟩
 rintro ⟨g,i,j⟩;unfold BT w;rw[ofBijective_apply,← map_sub,← B2]
 refine LS C2 (Az fun s=> ?_)
 have hz:=(LW _ _).mp (A4 (LG.1
  (A4 hb (9*g.1+3*i.1+j.1) (by omega))).2 s.1 s.2)
 have hd:(9*g.1+3*i.1+j.1)/9=g.1∧(9*g.1+3*i.1+j.1)%9/3=i.1 ∧
  (9*g.1+3*i.1+j.1)%3=j.1:= by omega
 simp only[AX,hd.1,hd.2.1,hd.2.2] at hz
 rw[y,y];exact LS (Int.cast (R:=ℚ)) hz.symm
private theorem Ct (d : ℕ) : F d = ∑ a ∈ range (d + 1), ((d.choose a : ℤ) * (if beq
 ((d - a) % 2) 0 then 1 else -1) : ℚ) • (AV 0 a * AV 1 (d - a) + AV 1 a * AV 2 (d -
 a) + AV 2 a * AV 0 (d - a)):=by
 rcases AZ with ⟨e,he⟩
 have hp:∀ g₁ g₂:Fin 3,(∑ i:Fin 3,∑ j:Fin 3,(w g₁ i-w g₂ j)^d) =∑ a∈range (d+1),
   ((d.choose a:ℤ)*(if beq ((d-a)%2) 0 then 1 else -1):ℚ) •
    (AV g₁ a*AV g₂ (d-a)):=fun g₁ g₂=>by
  have hx:∀ i j:Fin 3,(w g₁ i-w g₂ j)^d=∑ a∈range (d+1),
   ((d.choose a:ℤ)*(if beq ((d-a)%2) 0 then 1 else -1):ℚ) •
    (w g₁ i^a*w g₂ j^(d-a)):=fun i j=>by
   rw[MS,add_pow];refine V rfl fun a _=> ?_
   rw[neg_pow,Algebra.smul_def];rcases LP (d-a) with h | h
   · rw[show (-1:D)^(d-a)=1 by rw[← LR (d-a) 2,h];simp[pow_mul]]
     simp only[h,show beq 0 0=true from rfl,↓reduceIte];push_cast;ring1
   · rw[show (-1:D)^(d-a)= -1 by
      rw[← LR (d-a) 2,h];simp[MU,pow_mul]]
     simp only[h,show beq 1 0=false from rfl,false_eq_true,↓reduceIte];push_cast;ring1
  simp_rw[hx];rw[Finset.sum_comm];conv_lhs=>arg 2;ext i;rw[Finset.sum_comm]
  rw[Finset.sum_comm];refine V rfl fun a _=> ?_
  simp_rw[← M8];exact LS (_• ·) (by simp[AV,Fin.sum_univ_three];ring1)
 unfold F;rw[← Equiv.sum_comp e fun m=>BT m^d];simp_rw[he]
 rw[Fintype.sum_prod_type];simp_rw[Fintype.sum_prod_type];rw[Fin.sum_univ_three]
 change (∑ i,∑ j,(w 0 i-w 1 j)^d) +(∑ i,∑ j,(w 1 i-w 2 j)^d) +(∑ i,∑ j,
  (w 2 i-w 0 j)^d)=_
 rw[hp,hp,hp,← M7,← M7]
 exact V rfl fun a _=>by simp only[← MH]
private def K (k : ℕ) : ℕ := (k >>> 8) + (k % 256) * 65536
private def I4 (a b : ℕ) : ℕ := if ble a b then a else b
private theorem I5 (a b : ℕ) : I4 a b = a ∨ I4 a b = b:=by
 unfold I4;split_ifs<;>simp
private def Ke (k : ℕ) : ℕ:=
 let k1:=K k;let k2:=K k1
 I4 k (I4 k1 k2)
private def Kg (k : ℕ) : ℕ:=2*(k%16)+3*((k >>> 4)%16)+2*((k >>> 8)%16) +3*((k >>> 12)%16)+2*((k
 >>> 16)%16)+3*((k >>> 20)%16)
private def Ko {R : Type*} [CommRing R] (f : ℕ → R) (k : ℕ) : R:=
 f 0^(k%16)*f 1^((k >>> 4)%16)*f 2^((k >>> 8)%16) *
 f 3^((k >>> 12)%16)*f 4^((k >>> 16)%16)*f 5^((k >>> 20)%16)
private def Kq {R : Type*} [CommRing R] (f : ℕ → R) (k : ℕ) : R:=
 Ko f k+Ko f (K k)+Ko f (K (K k))
private theorem Ku (a b c : ℕ) (ha : a < 256) (_ : b < 256) : K (a + b * 256 + c *
 65536) = b + c * 256 + a * 65536:=by
 have h1:(a+b*256+c*65536)/256=b+c*256:= by omega
 have h2:(a+b*256+c*65536)%256=a:= by omega
 simp only[K,Nat.shiftRight_eq_div_pow];rw[h1,h2]
private theorem Kv (k : ℕ) (hk : k < 16777216) : K (K (K k)) = k:=by
 set a:=k%256;set q:=k/256;set b:=q%256;set c:=q/256
 have ha:a<256:=mod_lt k (by omega)
 have hb:b<256:=mod_lt q (by omega)
 have hc:c<256:= by have :=LR k 256;have :=LR q 256;omega
 have hk':k=a+b*256+c*65536:= by
  have :=LR k 256;have :=LR q 256;omega
 conv_lhs=>rw[hk']
 rw[Ku a b c ha hb,Ku b c a hb hc,Ku c a b hc ha,← hk']
private theorem Kt (k : ℕ) (hk : k < 16777216) : K k < 16777216:=by
 simp only[K,Nat.shiftRight_eq_div_pow];omega
private theorem Ks {R : Type*} [CommRing R] (f : ℕ → R) (k : ℕ) (hk : k < 16777216) : Kq
 f (K k) = Kq f k:=by unfold Kq;rw[Kv k hk];ring1
private theorem Kr {R : Type*} [CommRing R] (f : ℕ → R) (k : ℕ) (hk : k < 16777216) :
 Kq f (Ke k) = Kq f k:=by
 have hc:Ke k=k∨Ke k=K k∨Ke k=K (K k):= by
  unfold Ke;rcases I5 k (I4 (K k) (K (K k))) with h | h
  · exact Or.inl h
  · rcases I5 (K k) (K (K k)) with h' | h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h.trans h'))
 rcases hc with h | h | h
 · rw[h]
 · rw[h,Ks f k hk]
 · rw[h,Ks f _ (Kt k hk),Ks f k hk]
private def Kb (x : ℕ) : ℕ := 2 * (x % 16) + 3 * ((x / 16) % 16)
private theorem Kd (x : ℕ) :
 x % 256 % 16 = x % 16 ∧ x % 256 / 16 % 16 = x / 16 % 16 := by omega
private theorem Kk (k : ℕ) : Kg k = Kb (k % 256) + Kb ((k / 256) % 256) +
 Kb ((k / 65536) % 256):=by
 have d1:k/4096=k/256/16:=(Nat.div_div_eq_div_mul k 256 16).symm
 have d2:k/1048576=k/65536/16:=(Nat.div_div_eq_div_mul k 65536 16).symm
 simp only[Kg,Kb,Nat.shiftRight_eq_div_pow,(Kd k).1,(Kd k).2,(Kd
  (k/256)).1,(Kd (k/256)).2,(Kd (k/65536)).1,(Kd (k/65536)).2]
 change 2*(k%16)+3*(k/16%16)+2*(k/256%16) +3*(k/4096%16)+2*(k/65536%16)+3*(k/1048576%16)=_
 rw[d1,d2];omega
private theorem Kl (k : ℕ) (hk : k < 16777216) : Kg (K k) = Kg k:=by
 rw[Kk,Kk];set q:=k/256;set r:=k%256
 have hq:q<65536:= by omega
 have hr:r<256:=mod_lt k (by omega)
 have hrot:K k=q+r*65536:= by simp[K,Nat.shiftRight_eq_div_pow,q,r]
 have e0:(q+r*65536)%256=q%256:= by omega
 have e1:(q+r*65536)/256%256=q/256%256:= by omega
 have e2:(q+r*65536)/65536%256=r:= by
  have :(q+r*65536)/65536=r:= by omega
  rw[this];exact LQ hr
 have dq:k/65536=q/256:=(Nat.div_div_eq_div_mul k 256 256).symm;rw[hrot,e0,e1,e2,dq];omega
private theorem Kj (k : ℕ) (hk : k < 16777216) : Kg (Ke k) = Kg k:=by
 have hc:Ke k=k∨Ke k=K k∨Ke k=K (K k):= by
  unfold Ke;rcases I5 k (I4 (K k) (K (K k))) with h | h
  · exact Or.inl h
  · rcases I5 (K k) (K (K k)) with h' | h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h.trans h'))
 rcases hc with h | h | h
 · rw[h]
 · rw[h,Kl k hk]
 · rw[h,Kl _ (Kt k hk),Kl k hk]
private theorem Kf (k : ℕ) (hk : k < 16777216) : Ke k < 16777216:=by
 unfold Ke I4
 by_cases h1:ble k (if ble (K k) (K (K k)) then K k else K (K
  k))=true
 · rw[LM h1];exact hk
 · rw[LO h1];by_cases h2:ble (K k) (K (K k))=true
   · rw[LM h2];exact Kt k hk
   · rw[LO h2];exact Kt _ (Kt k hk)
private theorem Kc (x y : ℕ) (h : Kb (x % 256) + Kb (y % 256) ≤ 27) : (x + y) % 16
 = x % 16 + y % 16 ∧ (x + y) / 16 % 16 = x / 16 % 16 + y / 16 % 16 ∧ (x + y) / 256 = x / 256 + y /
 256 ∧ Kb ((x + y) % 256) = Kb (x % 256) + Kb (y % 256):=by
 have hr0:∀ u v:ℕ,u<256→v<256→Kb u+Kb v≤27 →(u+v)%16=u%16+v%16 ∧
  (u+v)/16%16=u/16%16+v/16%16∧u+v<256:= by
  intro u v hu hv huv;unfold Kb at huv
  have hd16:u/16<16∧v/16<16:= by omega
  have h1:(u+v)%16=u%16+v%16:= by omega
  have h2:(u+v)/16=u/16+v/16:= by omega
  have h3:u/16+v/16<16:= by
   have :u/16%16=u/16∧v/16%16=v/16:=
    ⟨LQ hd16.1,LQ hd16.2⟩
   rw[this.1,this.2] at huv;omega
  refine⟨h1,?_,by omega⟩
  rw[h2,LQ h3,LQ hd16.1,LQ hd16.2]
 set rx:=x%256;set ry:=y%256;set qx:=x/256;set qy:=y/256
 have hx:x=rx+256*qx:= by have :=LR x 256;omega
 have hy:y=ry+256*qy:= by have :=LR y 256;omega
 have hr:=hr0 rx ry (mod_lt x (by omega)) (mod_lt y (by omega)) h
 have hxy:x+y=(rx+ry)+256*(qx+qy):= by omega
 have s0:(x+y)%256=rx+ry:= by rw[hxy];omega
 have s1:(x+y)/256=qx+qy:= by rw[hxy];omega
 refine⟨?_,?_,s1,?_⟩
 · rw[← (Kd (x+y)).1,s0,hr.1,(Kd x).1,(Kd y).1]
 · rw[← (Kd (x+y)).2,s0,hr.2.1,(Kd x).2,(Kd y).2]
 · simp only[Kb,s0,hr.1,hr.2.1];omega
private theorem Kp {R : Type*} [CommRing R] (f : ℕ → R) (a b : ℕ) (ha : a < 16777216) (hb :
 b < 16777216) (hd : Kg a + Kg b ≤ 27) : Ko f (a + b) = Ko f a * Ko f b ∧ a + b <
 16777216 ∧ Kg (a + b) = Kg a + Kg b:=by
 rw[Kk a,Kk b] at hd
 rcases Kc a b (by linarith) with ⟨e0,e1,c1,d0⟩
 rcases Kc (a/256) (b/256) (by linarith) with ⟨e2,e3,c2,d1⟩
 rcases Kc (a/65536) (b/65536) (by linarith) with ⟨e4,e5,c3,d2⟩
 have dd:∀ z m n,z/(m*n)=z/m/n:=fun z m n=>(Nat.div_div_eq_div_mul z m n).symm
 have q65:(a+b)/65536=a/65536+b/65536:= by
  rw[dd (a+b) 256 256,c1,c2,← dd a 256 256,← dd b 256 256]
 have m2:(a+b)/256%16=a/256%16+b/256%16:= by rw[c1,e2]
 have m3:(a+b)/4096%16=a/4096%16+b/4096%16:= by
  rw[dd (a+b) 256 16,c1,e3,← dd a 256 16,← dd b 256 16]
 have m4:(a+b)/65536%16=a/65536%16+b/65536%16:= by rw[q65,e4]
 have m5:(a+b)/1048576%16=a/1048576%16+b/1048576%16:= by
  rw[dd (a+b) 65536 16,q65,e5,← dd a 65536 16,← dd b 65536 16]
 have hlt:a+b<16777216:= by
  have hz:(a+b)/16777216=0:= by
   rw[dd (a+b) 65536 256,q65,c3,← dd a 65536 256,← dd b 65536 256,Nat.div_eq_of_lt ha,
    Nat.div_eq_of_lt hb]
  exact Nat.lt_of_div_eq_zero (by norm_num) hz
 refine⟨?_,hlt,?_⟩
 · unfold Ko
   simp only[Nat.shiftRight_eq_div_pow]
   change f 0^((a+b)%16)*f 1^((a+b)/16%16)*f 2^((a+b)/256%16) *f 3^((a+b)/4096%16)*f
    4^((a+b)/65536%16) *f 5^((a+b)/1048576%16) =(f 0^(a%16)*f 1^(a/16%16)*f 2^(a/256%16) *f
    3^(a/4096%16)*f 4^(a/65536%16)*f 5^(a/1048576%16)) *(f 0^(b%16)*f 1^(b/16%16)*f 2^(b/256%16) *f
    3^(b/4096%16)*f 4^(b/65536%16)*f 5^(b/1048576%16))
   rw[e0,e1,m2,m3,m4,m5];simp only[MU];ring1
 · rw[Kk,Kk,Kk,d0,c1,d1,q65,d2];ring1
private inductive A2 : Type
 | z : A2
 | l : ℕ → ℤ → A2
 | b : A2 → A2 → A2
private def OH : A2 → A2 → A2
 | .z, .z => .z
 | a,b => .b a b
private def OB (k : ℕ) : ℤ → A2
 | .ofNat 0 => .z
 | .ofNat (n+1) => .l k (.ofNat (n+1))
 | .negSucc n => .l k (.negSucc n)
private def O7 : ℕ → ℕ → ℕ → ℤ → A2 → A2
 | 0, _, k, v, t => .b t (.l k v)
 | _+1,_,k,v,.z => .l k v
 | d+1,s,k,v,.l k' v' =>
   cond (beq k k') (OB k (v'+v))
     (cond (beq (s%2) 1)
       (cond (beq ((k' >>> (23-d))%2) 1)
         (.b .z (O7 d (s/2) k v (.l k' v'))) (.b (.l k' v') (.l k v)))
       (cond (beq ((k' >>> (23-d))%2) 1)
         (.b (.l k v) (.l k' v')) (.b (O7 d (s/2) k v (.l k' v')) .z)))
 | d+1,s,k,v,.b a b =>
   cond (beq (s%2) 1) (OH a (O7 d (s/2) k v b))
     (OH (O7 d (s/2) k v a) b)
private def O6 (k : ℕ) (v : ℤ) (t : A2) : A2:=
 match OB k v with
 | .z => t
 | .l k' v' => cond (beq k' 0) (O7 24 0 0 v' t) (O7 24 k' k' v' t)
 | .b _ _ => t
private def O5 : ℕ → ℕ → ℕ → A2 → ℤ
 | 0, _, _, _ => 0
 | _+1,_,_,.z => 0
 | _+1,_,k,.l k' v' => if beq k k' then v' else 0
 | d+1,s,k,.b a b =>
   cond (beq (s%2) 1) (O5 d (s/2) k b) (O5 d (s/2) k a)
private def O4 (k : ℕ) (t : A2) : ℤ := O5 24 k k t
private def Ny : ℕ → A2 → A2 → A2
 | 0, a, b => .b a b
 | _,.z,b => b
 | _,a,.z => a
 | n+1,.l k v,b => O7 (n+1) (k >>> (23-n)) k v b
 | n+1,a,.l k v => O7 (n+1) (k >>> (23-n)) k v a
 | n+1,.b l1 r1,.b l2 r2 => OH (Ny n l1 l2) (Ny n r1 r2)
private def h (a b : A2) : A2 := Ny 24 a b
private def OP (c : ℤ) : A2 → A2
 | .z => .z
 | .l k v => .l k (c*v)
 | .b l r => .b (OP c l) (OP c r)
private def a (c : ℤ) (t : A2) : A2 := if LV c 0 then .z else OP c t
private def I2 {α : Type} (k : ℕ) (f : ℕ → α) : α:=
 cond (beq k 0) (f 0) (f k)
private theorem I3 {α : Type} (k : ℕ) (f : ℕ → α) : I2 k f = f k:=by
 unfold I2;by_cases h:k=0
 · subst h;rfl
 · simp only[I1 h,Bool.cond_false]
private def OE (ka : ℕ) (va : ℤ) (kb : ℕ) (vb : ℤ) : A2:=
 let p:=va*vb;let b1:=K kb
 O6 (Ke (ka+K b1)) p (O6 (Ke (ka+b1)) p (O6 (Ke (ka+kb)) p .z))
private def OD (ka : ℕ) (va : ℤ) : A2 → A2
 | .z => .z
 | .l kb vb => OE ka va kb vb
 | .b l r => h (OD ka va l) (OD ka va r)
private def OC : A2 → A2 → A2
 | .z, _ => .z
 | .l ka va,b => OD ka va b
 | .b l r,b => h (OC l b) (OC r b)
private def OA : A2 → Bool
 | .z => true
 | .l _ v => LV v 0
 | .b a b => OA a&&OA b
private def u {R : Type*} [CommRing R] (f : ℕ → R) : A2 → R
 | .z => 0
 | .l k v => (v:R)*Kq f k
 | .b a b => u f a+u f b
private def OU (m : ℕ) : A2 → Prop
 | .z => True
 | .l k _ => k<16777216∧Kg k≤m
 | .b a b => OU m a∧OU m b
private theorem OI {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) (a b : A2) (ha : OU
 m a) (hb : OU m b) : u f (OH a b) = u f a + u f b ∧ OU m (OH a
 b):=by cases a<;>cases b<;>simp_all [OH,u,OU]
private theorem O8 {R : Type*} [CommRing R] (f : ℕ → R) (m n s k : ℕ) (v : ℤ) (t :
 A2) (hk : k < 16777216) (hd : Kg k ≤ m) (ht : OU m t) : u f (O7 n s k v t) =
 u f t + (v : R) * Kq f k ∧ OU m (O7 n s k v t):=by
 revert s t;induction n with
 | zero =>
   intro s t hs;refine⟨by simp[O7,u],?_⟩
   dsimp only[O7,OU];exact⟨hs,hk,hd⟩
 | succ n ih =>
   intro s q hs;cases q with
   | z => exact⟨by simp[O7,u],⟨hk,hd⟩⟩
   | l k' v' =>
     dsimp only[O7];cases hkk:beq k k'
     · rcases ih (s/2) (.l k' v') hs with ⟨e1,w1⟩
       cases beq (s%2) 1<;>cases beq ((k' >>> (23-n))%2) 1<;>
         simp_all [u,OU,add_comm]
     · have he:=Nat.beq_eq.mp hkk;subst he;dsimp only[cond]
       have hl:OB k (v'+v)=(if v'+v=0 then .z else .l k (v'+v)):= by
         rcases v'+v with (_ | _) | _<;>rfl
       rw[hl];split_ifs with hz
       · exact⟨by simp[u,← add_mul,← Int.cast_add,hz],trivial⟩
       · exact⟨by simp[u,Int.cast_add,add_mul],hs⟩
   | b l r =>
     dsimp only[O7];cases beq (s%2) 1
     · rcases ih (s/2) l hs.1 with ⟨e1,w1⟩
       rcases OI f m _ r w1 hs.2 with ⟨en,wn⟩
       exact⟨by dsimp only[cond];rw[en,e1];simp[u];ring1,wn⟩
     · rcases ih (s/2) r hs.2 with ⟨e1,w1⟩
       rcases OI f m l _ hs.1 w1 with ⟨en,wn⟩
       exact⟨by dsimp only[cond];rw[en,e1];simp[u,MO],wn⟩
private theorem O9 {R : Type*} [CommRing R] (f : ℕ → R) (m k : ℕ) (v : ℤ) (t : A2) (hk :
 k < 16777216) (hd : Kg k ≤ m) (ht : OU m t) : u f (O6 k v t) = u f t + (v : R) *
 Kq f k ∧ OU m (O6 k v t):=by
 have hl:OB k v=(if v=0 then .z else .l k v):= by rcases v with (_ | _) | _<;>rfl
 unfold O6;rw[hl];split_ifs with hv
 · simp[hv,ht]
 · by_cases hk0:k=0
   · subst hk0;exact O8 f m 24 0 0 v t hk hd ht
   · simp only[I1 hk0,Bool.cond_false]
     exact O8 f m 24 k k v t hk hd ht
private theorem Nz {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) (a b : A2) (ha : OU m
 a) (hb : OU m b) : u f (h a b) = u f a + u f b ∧ OU m (h a b):=by
 suffices ∀ n x y,OU m x→OU m y →u f (Ny n x y)=u f x+u f y∧OU m
  (Ny n x y) from this 24 a b ha hb
 intro n;induction n with
 | zero => intro x y hx hy;exact⟨rfl,hx,hy⟩
 | succ n ih =>
   intro x y hx hy;cases x with
   | z => exact⟨by simp[Ny,u],hy⟩
   | l k v =>
     cases y with
     | z => exact⟨by simp[Ny,u],hx⟩
     | l k' v' =>
       rcases O8 f m (n+1) (k >>> (23-n)) k v (.l k' v') hx.1 hx.2 hy with ⟨e,w⟩
       exact⟨by simpa[Ny,u,MP] using e,w⟩
     | b l r =>
       rcases O8 f m (n+1) (k >>> (23-n)) k v (.b l r) hx.1 hx.2 hy with ⟨e,w⟩
       exact⟨by simpa[Ny,u,MP] using e,w⟩
   | b l1 r1 =>
     cases y with
     | z => exact⟨by simp[Ny,u],hx⟩
     | l k v => exact O8 f m (n+1) (k >>> (23-n)) k v (.b l1 r1) hy.1 hy.2 hx
     | b l2 r2 =>
       rcases ih l1 l2 hx.1 hy.1 with ⟨el,wl⟩;rcases ih r1 r2 hx.2 hy.2 with ⟨er,wr⟩
       rcases OI f m _ _ wl wr with ⟨en,wn⟩
       exact⟨by simp only[Ny,en,el,er,u];ring1,wn⟩
private theorem OQ {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) (c : ℤ) (t : A2) (ht :
 OU m t) : u f (a c t) = (c : R) * u f t ∧ OU m (a c t):=by
 unfold a;by_cases hc:LV c 0=true
 · rw[LM hc,(LW _ _).mp hc];simp[u,OU]
 · rw[LO hc];induction t with
   | z => simp[OP,u,OU]
   | l k v => exact⟨by simp[OP,u,MI],ht⟩
   | b l r ihl ihr =>
     exact⟨by simp[OP,u,(ihl ht.1).1,(ihr ht.2).1,MN],
       (ihl ht.1).2,(ihr ht.2).2⟩
private theorem OF {R : Type*} [CommRing R] (f : ℕ → R) (m₁ m₂ : ℕ) (hm : m₁ + m₂ ≤ 27) (a
 b : A2) (ha : OU m₁ a) (hb : OU m₂ b) : u f (OC a b) = u f a * u f b ∧
 OU (m₁ + m₂) (OC a b):=by
 have hadd:∀ x y:ℕ,x<16777216→Kg x≤m₁→y<16777216→Kg y≤m₂ →x+y<16777216∧Ke
  (x+y)<16777216∧Kg (Ke (x+y))≤m₁+m₂ ∧
       Ko f (x+y)=Ko f x*Ko f y:=fun x y hx dx hy dy=>by
   rcases Kp f x y hx hy (by omega) with ⟨em,hlt,ed⟩
   exact⟨hlt,Kf _ hlt,(Kj _ hlt).trans_le (ed.trans_le (Nat.add_le_add dx dy)),em⟩
 have radd:∀ x y:ℕ,Kg x≤m₁→Kg y≤m₂ →
     K (x+y)=K x+K y:=fun x y dx dy=>by
   have hd:Kb (x%256)+Kb (y%256)≤27:= by
     rw[Kk] at dx dy;omega
   have c1:=(Kc x y hd).2.2.1
   have hmd:(x+y)%256=x%256+y%256:= by
     have :=LR (x+y) 256;have :=LR x 256;have :=LR y 256;omega
   simp only[K,Nat.shiftRight_eq_div_pow,c1,hmd];ring1
 have h1:∀ (ka:ℕ) (va:ℤ),ka<16777216→Kg ka≤m₁→∀ (t:A2),OU m₂ t →u f (OD ka va
  t)=((va:R)*Kq f ka)*u f t ∧
       OU (m₁+m₂) (OD ka va t):= by
   intro ka va hka hda t;induction t with
   | z => exact fun _=>⟨by simp[OD,u],trivial⟩
   | l kb vb =>
     rintro ⟨hkb,hdb⟩;set b1:=K kb;set b2:=K b1;set a1:=K ka;set a2:=K a1
     have k1l:=Kt kb hkb;have k1d:Kg b1≤m₂:=(Kl kb hkb).symm ▸ hdb
     have k2l:=Kt b1 k1l;have k2d:Kg b2≤m₂:=(Kl b1 k1l).symm ▸ k1d
     have a1l:=Kt ka hka;have a1d:Kg a1≤m₁:=(Kl ka hka).symm ▸ hda
     have a2l:=Kt a1 a1l;have a2d:Kg a2≤m₁:=(Kl a1 a1l).symm ▸ a1d
     rcases hadd ka kb hka hda hkb hdb with ⟨u0,l0,d0,m00⟩
     rcases hadd ka b1 hka hda k1l k1d with ⟨u1,l1,d1,m01⟩
     rcases hadd ka b2 hka hda k2l k2d with ⟨u2,l2,d2,m02⟩
     rcases O9 f (m₁+m₂) _ (va*vb) .z l0 d0 trivial with ⟨e0,w0⟩
     rcases O9 f (m₁+m₂) _ (va*vb) _ l1 d1 w0 with ⟨e1,w1⟩
     rcases O9 f (m₁+m₂) _ (va*vb) _ l2 d2 w1 with ⟨e2,w2⟩
     refine⟨?_,w2⟩;dsimp only[OD,OE]
     rw[e2,e1,e0,u,Kr f _ u0,Kr f _ u1,Kr f _ u2];unfold Kq
     rw[radd ka kb hda hdb,radd a1 b1 a1d k1d,radd ka b1 hda k1d,radd a1 b2 a1d k2d,radd ka b2 hda
      k2d,show K b2=kb from Kv kb hkb,radd a1 kb a1d hdb,m00,m01,m02,(hadd a1 kb a1l
      a1d hkb hdb).2.2.2,(hadd a1 b1 a1l a1d k1l k1d).2.2.2,(hadd a1 b2 a1l a1d k2l k2d).2.2.2,
      (hadd a2 kb a2l a2d hkb hdb).2.2.2,(hadd a2 b1 a2l a2d k1l k1d).2.2.2,(hadd a2 b2 a2l a2d k2l
      k2d).2.2.2]
     simp only[u,Kq];push_cast;ring1
   | b l r ihl ihr =>
     intro hbt;rcases ihl hbt.1 with ⟨el,wl⟩;rcases ihr hbt.2 with ⟨er,wr⟩
     rcases Nz f (m₁+m₂) _ _ wl wr with ⟨ea,wa⟩
     exact⟨by simp only[OD,u,ea,el,er];ring1,wa⟩
 induction a with
 | z => exact⟨by simp[OC,u],trivial⟩
 | l ka va => exact h1 ka va ha.1 ha.2 b hb
 | b l r ihl ihr =>
   rcases ihl ha.1 with ⟨el,wl⟩;rcases ihr ha.2 with ⟨er,wr⟩
   rcases Nz f (m₁+m₂) _ _ wl wr with ⟨ea,wa⟩
   exact⟨by simp only[OC,u,ea,el,er];ring1,wa⟩
private theorem O1 {R : Type*} [CommRing R] (f : ℕ → R) {t : A2} (h : OA t =
 true) : u f t = 0:=by
 induction t with
 | z => rfl
 | l _ v => simp[u,(LW _ _).mp h]
 | b l r ihl ihr =>
   rcases LG.1 h with ⟨hl,hr⟩;simp[u,ihl hl,ihr hr]
private def K7 (k : ℕ) (c : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
 | [] => [(k, c)]
 | p :: xs=>if beq k p.1 then (p.1,p.2+c) :: xs else p :: K7 k c xs
private def KA : ℕ → List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ) → List (ℕ × ℤ)
 | 0, l0, _, _ => l0
 | r+1,l0,l1,l2 =>
   KA r l1 l2 (l1.foldr (fun p acc=>K7 (p.1+1) (-p.2) acc)
     (l0.map (fun p=>(p.1+16,p.2))))
private def K8 (k : ℕ) : List (ℕ × ℤ) := KA k [(0, 3)] [] [(1, -2)]
private theorem K9 (g : Fin 3) (k : ℕ) (hk : k ≤ 27) : (∀ p ∈ K8 k, p.1 < 256 ∧ 2 *
 (p.1 % 16) + 3 * (p.1 / 16) = k) ∧ ((K8 k).map (fun p => (p.2 : D) * ((AW g) ^ (p.1 %
 16) * (AY g) ^ (p.1 / 16)))).sum = AV g k:=by
 let ev (L:List (ℕ×ℤ)):D:=
   (L.map (fun p=>(p.2:D)*((AW g)^(p.1%16)*(AY g)^(p.1/16)))).sum
 let ok (n:ℕ) (L:List (ℕ×ℤ)):Prop:=
   (∀ p∈L,p.1<256∧2*(p.1%16)+3*(p.1/16)=n)∧ev L=AV g n
 have hins:∀ (n q:ℕ) (c:ℤ) (L:List (ℕ×ℤ)),q<256→2*(q%16)+3*(q/16)=n →(∀ p∈L,
  p.1<256∧2*(p.1%16)+3*(p.1/16)=n) →(∀ p∈K7 q c L,p.1<256∧2*(p.1%16)+3*(p.1/16)=n) ∧ev (K7
  q c L)=(c:D)*((AW g)^(q%16)*(AY g)^(q/16))+ev L:=
         by
   intro n q c L hq1 hq2;induction L with
   | nil => exact fun _=>⟨by simp[K7,hq1,hq2],by simp[K7,ev]⟩
   | cons p xs ih =>
     intro hL;unfold K7
     by_cases he:beq q p.1=true
     · rw[LM he];have hqp:q=p.1:=Nat.beq_eq.mp he;subst hqp
       refine⟨fun r hr=> ?_,by simp only[ev,List.map_cons,List.sum_cons,Int.cast_add];ring1⟩
       rcases List.mem_cons.mp hr with rfl | hr
       · exact hL p List.mem_cons_self
       · exact hL r (List.mem_cons_of_mem p hr)
     · rw[LO he]
       rcases ih (fun r hr=>hL r (List.mem_cons_of_mem p hr)) with ⟨b1,e1⟩
       refine⟨fun r hr=>(List.mem_cons.mp hr).elim (fun h=>h ▸ hL p List.mem_cons_self) (b1 r),?_⟩
       simp only[ev,List.map_cons,List.sum_cons] at e1 ⊢;rw[e1];ring1
 rcases KB (w g 0) (w g 1) (w g 2) (AT g)
   with ⟨h0,h1,h2,hrec⟩
 have hgo:∀ (r m:ℕ) (l0 l1 l2:List (ℕ×ℤ)),m+r≤27 →
     ok m l0→ ok (m+1) l1→ ok (m+2) l2→ ok (m+r) (KA r l0 l1 l2):= by
   intro r;induction r with
   | zero => intro m l0 _ _ _ h _ _;simpa[KA] using h
   | succ r ih =>
     intro m l0 l1 l2 hmr o0 o1 o2
     have h3:ok (m+3) (l1.foldr (fun p acc=>K7 (p.1+1) (-p.2) acc)
         (l0.map (fun p=>(p.1+16,p.2)))):= by
       have hm0:(∀ p∈l0.map (fun p=>(p.1+16,p.2)),p.1<256∧2*(p.1%16)+3*(p.1/16)=m+3) ∧
           ev (l0.map (fun p=>(p.1+16,p.2)))=AY g*ev l0:= by
         refine⟨fun p hp=> ?_,?_⟩
         · rcases List.mem_map.mp hp with ⟨q,hq,rfl⟩
           rcases o0.1 q hq with ⟨q1,q2⟩;omega
         · simp only[ev,List.map_map,← List.sum_map_mul_left]
           refine LS List.sum (List.map_congr_left fun q hq=> ?_)
           rcases o0.1 q hq with ⟨q1,q2⟩;dsimp only[Function.comp_apply]
           rw[show (q.1+16)%16=q.1%16 by omega,
             show (q.1+16)/16=q.1/16+1 by omega,pow_succ];ring1
       have hfl:∀ (M:List (ℕ×ℤ)),(∀ q∈M,q.1<256∧2*(q.1%16)+3*(q.1/16)=m+1) →
           (∀ p∈M.foldr (fun p acc=>K7 (p.1+1) (-p.2) acc)
             (l0.map (fun p=>(p.1+16,p.2))),
             p.1<256∧2*(p.1%16)+3*(p.1/16)=m+3) ∧
           ev (M.foldr (fun p acc=>K7 (p.1+1) (-p.2) acc)
             (l0.map (fun p=>(p.1+16,p.2))))= -AW g*ev M+AY g*ev l0:= by
         intro M;induction M with
         | nil => exact fun _=>⟨hm0.1,by simp[ev,hm0.2]⟩
         | cons q qs ihq =>
           intro hM
           rcases ihq (fun x hx=>hM x (List.mem_cons_of_mem q hx)) with ⟨bq,eq⟩
           rcases hM q List.mem_cons_self with ⟨q1,q2⟩
           have qm:(q.1+1)%16=q.1%16+1∧(q.1+1)/16=q.1/16:= by omega
           rcases hins (m+3) (q.1+1) (-q.2) _ (by omega) (by omega) bq with ⟨bi,ei⟩
           refine⟨bi,?_⟩;rw[foldr_cons,ei,eq,qm.1,qm.2,pow_succ]
           simp only[ev,List.map_cons,List.sum_cons,Int.cast_neg];ring1
       rcases hfl l1 o1.1 with ⟨bf,ef⟩;refine⟨bf,?_⟩
       rw[ef,o1.2,o0.2];dsimp only[AV,AW,AY];have hrm:=hrec m;dsimp only at hrm
       rw[hrm];ring1
     simpa[KA,show m+1+r=m+(r+1) by omega] using
       ih (m+1) l1 l2 _ (by omega) o1 o2 h3
 have o0:ok 0 [(0,3)]:=⟨by simp,by simpa[ev,AV] using h0.symm⟩
 have o1:ok 1 []:=⟨by simp,by simpa[ev,AV] using h1.symm⟩
 have ho2e:ev [(1,-2)]=AV g 2:= by
   have he:ev [(1,-2)]=(-2:D)*AW g:= by simp[ev]
   rw[he];dsimp only[AV,AW] at h2 ⊢;exact h2.symm
 have o2:ok 2 [(1,-2)]:=⟨by simp,ho2e⟩
 simpa[K8,ok] using hgo k 0 [(0,3)] [] [(1,-2)] (by omega) o0 o1 o2
private def f : ℕ → ℕ → ℕ
 | _, 0 => 1
 | 0,_+1 => 0
 | n+1,k+1 => f n k*(n+1)/(k+1)
private theorem F8 : ∀ n k, f n k = n.choose k
 | _, 0 => by simp [f]
 | 0, _ + 1 => by simp [f]
 | n + 1, k + 1 => by
   rw[f,F8 n k,MJ,Nat.add_one_mul_choose_eq,Nat.mul_div_cancel _ (Nat.succ_pos
    k)]
private def OL (d a : ℕ) : A2:=
 let sgn:ℤ:=(f d a:ℤ)*(if beq ((d-a)%2) 0 then 1 else -1)
 (K8 a).foldl (fun ac pa=>
  (K8 (d-a)).foldl (fun ac2 pb=>
   O6 (Ke (pa.1+pb.1*256)) (sgn*pa.2*pb.2) ac2) ac) .z
private def OM (d o : ℕ) : ℕ → A2
 | 0 => .z
 | r+1 => h (OL d (o+r)) (OM d o r)
private def OK (d : ℕ) : A2 := OM d 0 (d + 1)
private theorem ON (d o r : ℕ) (hd : d ≤ 27) (hor : o + r ≤ d + 1) : u s
 (OM d o r) = ∑ i ∈ range r, ((d.choose (o + i) : ℤ) * (if beq ((d - (o + i)) % 2) 0 then
 1 else -1) : ℚ) • (AV 0 (o + i) * AV 1 (d - (o + i)) + AV 1 (o + i) * AV 2 (d - (o
 + i)) + AV 2 (o + i) * AV 0 (d - (o + i))) ∧ OU d (OM d o r):=by
 have hpair:∀ (a:ℕ),a≤d→∀ acc,OU d acc →
     let sgn:ℤ:=(d.choose a:ℤ)*(if beq ((d-a)%2) 0 then 1 else -1)
     let res:=(K8 a).foldl (fun ac pa=>
       (K8 (d-a)).foldl (fun ac2 pb=>
         O6 (Ke (pa.1+pb.1*256)) (sgn*pa.2*pb.2) ac2) ac) acc
     u s res=u s acc+(sgn:ℚ) •(AV 0 a*AV 1 (d-a)+AV 1 a*AV 2
      (d-a) +
        AV 2 a*AV 0 (d-a))∧OU d res:= by
   intro a had acc hacc sgn
   have hmon:∀ pa pb,pa<256→2*(pa%16)+3*(pa/16)=a →pb<256→2*(pb%16)+3*(pb/16)=d-a →Ke
    (pa+pb*256)<16777216∧Kg (Ke (pa+pb*256))≤d ∧Kq s (Ke (pa+pb*256)) =(AW
    0^(pa%16)*AY 0^(pa/16)) *(AW 1^(pb%16)*AY 1^(pb/16)) +(AW 1^(pa%16)*AY
    1^(pa/16)) *(AW 2^(pb%16)*AY 2^(pb/16)) +(AW 2^(pa%16)*AY 2^(pa/16)) *
           (AW 0^(pb%16)*AY 0^(pb/16)):= by
     intro pa pb hpa hda hpb hdb;set k:=pa+pb*256
     have hk:k<16777216:= by dsimp[k];omega
     have hkb:k%256=pa∧k/256=pb∧k/65536=0:= by dsimp[k];omega
     have hdk:Kg k≤d:= by
       rw[Kk k,hkb.1,hkb.2.1,LQ hpb,hkb.2.2]
       unfold Kb;rw[LQ (show pa/16<16 by omega),
         LQ (show pb/16<16 by omega)];omega
     refine⟨Kf k hk,(Kj k hk).trans_le hdk,?_⟩
     rw[Kr s k hk];unfold Kq Ko
     have r1:K k=pb+pa*65536:= by
       simp only[K,Nat.shiftRight_eq_div_pow,hkb.1,hkb.2.1]
     have r2:K (K k)=pa*256+pb*65536:= by
       rw[r1];simp only[K,Nat.shiftRight_eq_div_pow]
       have :(pb+pa*65536)/256=pa*256∧(pb+pa*65536)%256=pb:= by omega
       rw[this.1,this.2]
     rw[r2,r1];simp only[k,Nat.shiftRight_eq_div_pow,s]
     have mk_eq:∀ (x y:ℕ),x<256→y<256 →(x+y*256)%16=x%16∧(x+y*256)/16%16=x/16 ∧
      (x+y*256)/256%16=y%16∧(x+y*256)/4096%16=y/16 ∧(x+y*256)/65536%16=0∧(x+y*256)/1048576%16=0 ∧
      (y+x*65536)%16=y%16∧(y+x*65536)/16%16=y/16 ∧(y+x*65536)/256%16=0∧(y+x*65536)/4096%16=0 ∧
      (y+x*65536)/65536%16=x%16∧(y+x*65536)/1048576%16=x/16 ∧
      (x*256+y*65536)%16=0∧(x*256+y*65536)/16%16=0 ∧
      (x*256+y*65536)/256%16=x%16∧(x*256+y*65536)/4096%16=x/16 ∧(x*256+y*65536)/65536%16=y%16 ∧
         (x*256+y*65536)/1048576%16=y/16:=fun _ _ _ _=>
       ⟨by omega,by omega,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega,by omega⟩
     rcases mk_eq pa pb hpa hpb with ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,
       c13,c14,c15,c16,c17,c18⟩
     rw[c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18];simp only[MV];ring1
   let fM:Fin 3→ℕ×ℤ→ D:=fun g p=>
     (p.2:D)*(AW g^(p.1%16)*AY g^(p.1/16))
   have hin :∀ pa:ℕ×ℤ,pa.1<256→2*(pa.1%16)+3*(pa.1/16)=a →∀ (L:List (ℕ×ℤ)),(∀ pb∈L,
    pb.1<256∧2*(pb.1%16)+3*(pb.1/16)=d-a) →∀ ac,OU d ac →
       let r:=L.foldl (fun ac2 pb=>
         O6 (Ke (pa.1+pb.1*256)) (sgn*pa.2*pb.2) ac2) ac
       u s r=u s ac+(sgn:D) *(fM 0 pa*(L.map (fM 1)).sum+fM 1 pa*(L.map
        (fM 2)).sum +
          fM 2 pa*(L.map (fM 0)).sum)∧OU d r:= by
     intro pa hpa hda L;induction L with
     | nil => intro _ ac hac;simp[hac]
     | cons pb pbs ih =>
       intro hL ac hac;rcases hL pb List.mem_cons_self with ⟨hpb,hdb⟩
       rcases hmon pa.1 pb.1 hpa hda hpb hdb with ⟨hl,hdg,ho⟩
       rcases O9 s d _ (sgn*pa.2*pb.2) ac hl hdg hac with ⟨e1,w1⟩
       rcases ih (fun q hq=>hL q (List.mem_cons_of_mem pb hq)) _ w1 with ⟨e2,w2⟩
       refine⟨?_,w2⟩;simp only[List.foldl_cons,List.map_cons,List.sum_cons,e2,e1,ho,fM,
         Int.cast_mul];ring1
   have hout:∀ (L:List (ℕ×ℤ)),(∀ pa∈L,pa.1<256∧2*(pa.1%16)+3*(pa.1/16)=a) →∀ ac,OU d ac →
       let r:=L.foldl (fun ac1 pa=>(K8 (d-a)).foldl (fun ac2 pb=>
         O6 (Ke (pa.1+pb.1*256)) (sgn*pa.2*pb.2) ac2) ac1) ac
       u s r=u s ac+(sgn:D) *((L.map (fM 0)).sum*AV 1 (d-a)+(L.map
        (fM 1)).sum*AV 2 (d-a) +
          (L.map (fM 2)).sum*AV 0 (d-a))∧OU d r:= by
     intro L;induction L with
     | nil => intro _ ac hac;simp[hac]
     | cons pa pas ih =>
       intro hL ac hac;rcases hL pa List.mem_cons_self with ⟨hpa,hda⟩
       rcases hin pa hpa hda (K8 (d-a)) (K9 0 (d-a) (by omega)).1 ac hac
         with ⟨e1,w1⟩
       rw[(K9 1 (d-a) (by omega)).2,(K9 2 (d-a) (by omega)).2,
         (K9 0 (d-a) (by omega)).2] at e1
       rcases ih (fun q hq=>hL q (List.mem_cons_of_mem pa hq)) _ w1 with ⟨e2,w2⟩
       refine⟨?_,w2⟩;simp only[List.foldl_cons,List.map_cons,List.sum_cons,e2,e1];ring1
   rcases hout (K8 a) (K9 0 a (by omega)).1 acc hacc with ⟨he,hw⟩
   rw[(K9 0 a (by omega)).2,(K9 1 a (by omega)).2,
     (K9 2 a (by omega)).2] at he
   refine⟨?_,hw⟩;rw[he,Algebra.smul_def,map_intCast]
 induction r with
 | zero => exact⟨by simp[OM,u],trivial⟩
 | succ r ih =>
   rcases hpair (o+r) (by omega) .z trivial with ⟨e1,w1⟩
   rcases ih (by omega) with ⟨e2,w2⟩
   have hqp:OL d (o+r)=(K8 (o+r)).foldl (fun ac pa=>
       (K8 (d-(o+r))).foldl (fun ac2 pb=>
         O6 (Ke (pa.1+pb.1*256))
           (((d.choose (o+r):ℤ)*(if beq ((d-(o+r))%2) 0 then 1 else -1)) *
             pa.2*pb.2) ac2) ac) .z:= by unfold OL;rw[F8]
   rw[← hqp] at e1 w1
   rcases Nz s d (OL d (o+r)) (OM d o r) w1 w2 with ⟨ea,wa⟩;refine⟨?_,wa⟩
   change u s (h (OL d (o+r)) (OM d o r))=_
   rw[ea,e1,e2,M6,u,MR,MP]
   exact LS (_+ ·) (by push_cast;split_ifs<;>rfl)
private theorem OO (d : ℕ) (hd : d ≤ 27) : u s (OK d) = F d ∧ OU d (OK
 d):=by
 rcases ON d 0 (d+1) hd (Nat.zero_add (d+1)).le with ⟨he,hw⟩
 refine⟨he.trans ((V rfl fun _ _=> ?_).trans (Ct d).symm),hw⟩
 simp only[MR]
private def OJ (L : List (ℕ × ℤ)) : A2:=L.foldl (fun acc p=>O6 p.1 p.2 acc) .z
private def O2 : ℕ → A2
 | 0 => OJ [(1, 1)]
 | 1 => OJ [(272,-1),(4097,1)]
 | 2 => OJ [(3,-2),(32,3),(258,-10),(513,-10),(4112,-30)]
 | 3 => OJ [(4,3),(33,-12),(259,28),(288,-42),(514,70),(769,28),(4113,210),
   (4368,210),(8193,-42)]
 | 4 => OJ [(274,-2),(529,-5),(784,-2),(4099,2),(4128,-3),(4354,5),(4609,2),
   (8208,3)]
 | 5 => OJ [(6,2),(35,-24),(64,3),(261,44),(290,-330),(516,330),(545,-1320),
   (771,616),(800,-924),(1026,330),(1281,44),(4115,990),(4144,-330),(4370,4620),
   (4625,4620),(4880,990),(8195,-924),(8224,1386),(8450,-1320),(8705,-330),(12304,
   -330)]
 | _ => .z
private def m : ℕ → ℕ
 | 0 => 2 | 1 => 5 | 2 => 6 | 3 => 8 | 4 => 9 | 5 => 12 | _ => 0
private def BL : ℕ → ℤ
 | 0 => -12 | 1 => 60 | 2 => 6 | 3 => 4 | 4 => 252 | 5 => 6 | _ => 1
private def BC (i : ℕ) : D:=((BL i:ℚ)⁻¹)•F (m i)
private def OV (m : ℕ) : A2 → Bool
 | .z => true
 | .l k _ => ble (k+1) 16777216&&ble (Kg k) m
 | .b a b => OV m a&&OV m b
private theorem OW (m : ℕ) : ∀ {t}, OV m t = true → OU m t
 | .z, _ => trivial
 | .l _ _, h => by
   rcases LG.1 h with ⟨h1,h2⟩;exact⟨LF.1 h1,LF.1 h2⟩
 | .b _ _,h => by
   rcases LG.1 h with ⟨h1,h2⟩;exact⟨OW m h1,OW m h2⟩
private theorem O3 (i : ℕ) : u s (O2 i) = (if i < 6 then BC i else 0) ∧
 OU (m i) (O2 i):=by
 have hwf:W 6 (fun j=>OV (m j) (O2 j))=true:=rfl
 have hsc:W 6 (fun j=>OA (h (a (BL j) (O2 j)) (a (-1) (OK
  (m j)))))=true:=rfl
 by_cases hi:i<6
 · rw[LM hi]
   have hw:OU (m i) (O2 i):=OW _ (A4 hwf i hi);refine⟨?_,hw⟩
   have hd:m i≤27:= by
     rcases (show i=0∨i=1∨i=2∨i=3∨i=4∨i=5 by omega) with
       rfl | rfl | rfl | rfl | rfl | rfl<;>simp[m]
   have hz:=O1 s (A4 hsc i hi)
   rcases OO (m i) hd with ⟨hqe,hqw⟩
   rcases OQ s (m i) (BL i) (O2 i) hw with ⟨e1,w1⟩
   rcases OQ s (m i) (-1) (OK (m i)) hqw with ⟨e2,w2⟩
   rw[(Nz s (m i) _ _ w1 w2).1,e1,e2,hqe] at hz
   have hne:(BL i:ℚ)≠0:= by
     rcases (show i=0∨i=1∨i=2∨i=3∨i=4∨i=5 by omega) with
       rfl | rfl | rfl | rfl | rfl | rfl<;>norm_num[BL]
   have heq:(BL i:ℚ)•u s (O2 i)=F (m i):= by
     rw[Algebra.smul_def,map_intCast];simp only[Int.cast_neg,Int.cast_one] at hz
     linear_combination hz
   unfold BC;rw[← heq,MC,inv_mul_cancel₀ hne,MF]
 · rw[LO hi]
   have hg:O2 i=.z:= by
     match i with
     | 0 | 1 | 2 | 3 | 4 | 5 => omega
     | _+6 => rfl
   rw[hg];exact⟨rfl,trivial⟩
private inductive A0 : Type
 | l : ℤ → A0
 | b : A0 → A0 → A0
 | z : ℕ → A0 → A0
private def Hr : ℕ → A0 → Bool
 | d, .l c => LV c 0 || beq d 0
 | d,.b x y => Hr d x&&Hr d y
 | d,.z i x => ble (i+1) 6&&ble (m i) d&&Hr (d-m i) x
private def k : A0 → A2
 | .l c => O6 0 c .z
 | .b a b => h (k a) (k b)
 | .z i a => OC (O2 i) (k a)
private def j {R : Type*} [CommRing R] (g : ℕ → R) : A0 → R
 | .l c => (c : R)
 | .b a b => j g a+j g b
 | .z i a => g i*j g a
private theorem Hq : ∀ (d : ℕ) (e : A0), d ≤ 27 → Hr d e = true → u s
 (k e) = (3 : D) * j BC e ∧ OU d (k e)
 | d, .l c, _, _ => by
   rcases O9 s d 0 c .z (by omega) (Nat.zero_le d) trivial with ⟨he,hw⟩
   have ho:Kq s 0=3:= by
     unfold Kq Ko K;simp only[Nat.zero_mod,Nat.zero_shiftRight,MV];norm_num
   exact⟨by simp only[k,he,u,ho,j];ring1,hw⟩
 | d,.b a b,hd,hok => by
   rcases LG.1 hok with ⟨ha,hb⟩
   rcases Hq d a hd ha with ⟨ea,wa⟩;rcases Hq d b hd hb with ⟨eb,wb⟩
   rcases Nz s d _ _ wa wb with ⟨e1,w1⟩
   exact⟨by simp only[k,j,e1,ea,eb];ring1,w1⟩
 | d,.z i a,hd,hok => by
   simp only[Hr,LG,LF] at hok;rcases hok with ⟨⟨hi6,hid⟩,ha⟩
   rcases Hq (d-m i) a (by omega) ha with ⟨ea,wa⟩
   rcases O3 i with ⟨eg,wg⟩;rw[LM (show i<6 from hi6)] at eg
   rcases OF s (m i) (d-m i) (by omega) _ _ wg wa with ⟨e1,w1⟩
   exact⟨by simp only[k,j,e1,eg,ea];ring1,
     (show m i+(d-m i)=d by omega) ▸ w1⟩
private theorem Cy (d : ℕ) (hd : d ≤ 27) (den : ℤ) (e : A0) (hh : Hr d e = true)
 (hz : OA (h (k e) (a (-3 * den) (OK d))) = true) : (den : ℚ) • F d =
 j BC e:=by
 rcases Hq d e hd hh with ⟨ee,we⟩;rcases OO d hd with ⟨eq,wq⟩
 rcases OQ s d (-3*den) (OK d) wq with ⟨es,ws⟩;have h0:=O1 s hz
 rw[(Nz s d _ _ we ws).1,ee,es,eq] at h0
 refine LJ ((smul_eq_zero.mp (show (3:ℚ) •
  ((den:ℚ)•F d-j BC e)=0 from ?_)).resolve_left (by norm_num))
 simp only[Algebra.smul_def,map_ofNat,map_intCast (algebraMap ℚ D)]
 push_cast at h0;linear_combination -h0
private theorem CV : F 0 = 27 := by unfold F; norm_num
private theorem CW : F 1 = 0 :=
 (OO 1 (by omega)).1.symm.trans (O1 s rfl)
private theorem Cg : F 3 = 0 :=
 (OO 3 (by omega)).1.symm.trans (O1 s rfl)
private def AR : A0:=.z 0 (.z 0 (.l 12))
private theorem DJ : OA (h (k AR) (a (-3 * 1) (OK 4))) = true :=
 rfl
private theorem D8 : (1 : ℚ) • F 4 = j BC AR :=
 Cy 4 (by omega) 1 AR rfl DJ
private def AS : A0:=.z 1 (.z 0 (.l (-210)))
private theorem DK : OA (h (k AS) (a (-3 * 1) (OK 7))) = true :=
 rfl
private theorem D9 : (1 : ℚ) • F 7 = j BC AS :=
 Cy 7 (by omega) 1 AS rfl DK
private def AI : A0:=.b (.z 0 (.b (.z 0 (.b (.z 2 (.l (-42))) (.z 0 (.z 0 (.z 0 (.l
 (-42))))))) (.z 3 (.l (-18))))) (.z 1 (.z 1 (.l 630)))
private theorem DA : OA (h (k AI) (a (-3 * 1) (OK 10))) = true
 := rfl
private theorem Cz : (1 : ℚ) • F 10 = j BC AI :=
 Cy 10 (by omega) 1 AI rfl DA
private def AJ : A0:=.b (.z 1 (.b (.z 2 (.l 110)) (.z 0 (.z 0 (.z 0 (.l 1650)))))) (.z 4 (.z
 0 (.l (-1210))))
private theorem DB : OA (h (k AJ) (a (-3 * 1) (OK 11))) = true
 := rfl
private theorem D0 : (1 : ℚ) • F 11 = j BC AJ :=
 Cy 11 (by omega) 1 AJ rfl DB
section
open A0 (l b z)
private def AK : A0:=b (z 1 (b (z 0 (b (z 2 (l (-1144))) (z 0 (z 0 (z 0 (l
 (-32175))))))) (z 3 (l 429)))) (z 4 (z 0 (z 0 (l 18590))))
end
private theorem DC : OA (h (k AK) (a (-3 * 5) (OK 13))) = true
 := rfl
private theorem D1 : (5 : ℚ) • F 13 = j BC AK :=
 Cy 13 (by omega) 5 AK rfl DC
section
open A0 (l b z)
private def AL : A0:=b (z 0 (b (z 0 (b (z 0 (b (z 0 (b (z 2 (l 24409)) (z 0 (z
 0 (z 0 (l 24849)))))) (z 3 (l 7931)))) (z 1 (z 1 (l (-718410)))))) (b (z 5 (l (-1491)))
 (z 2 (z 2 (l 1001)))))) (b (z 4 (z 1 (l 200970))) (z 3 (z 2 (l 231))))
end
private theorem DD : OA (h (k AL) (a (-3 * 45) (OK 14))) = true
 := rfl
private theorem D2 : (45 : ℚ) • F 14 = j BC AL :=
 Cy 14 (by omega) 45 AL rfl DD
section
open A0 (l b z)
private def AM : A0:=b (z 1 (b (z 0 (b (z 0 (b (z 2 (l (-2912))) (z 0 (z 0 (z 0
 (l 28665)))))) (z 3 (l (-1183))))) (z 1 (z 1 (l 13650))))) (z 4 (b (z 2 (l 910)) (z 0
 (z 0 (z 0 (l (-16380)))))))
end
private theorem DE : OA (h (k AM) (a (-3 * 2) (OK 15))) = true
 := rfl
private theorem D3 : (2 : ℚ) • F 15 = j BC AM :=
 Cy 15 (by omega) 2 AM rfl DE
section
open A0 (l b z)
private def AN : A0:=b (z 1 (b (z 0 (b (z 0 (b (z 0 (b (z 2 (l 310760)) (z 0 (z
 0 (z 0 (l (-1089513))))))) (z 3 (l 47005)))) (z 1 (z 1 (l 482970))))) (b (z 5 (l 4947))
 (z 2 (z 2 (l 2431)))))) (z 4 (b (z 0 (b (z 2 (l (-100572))) (z 0 (z 0 (z 0 (l
 637245)))))) (z 3 (l 9537))))
end
private theorem DF : OA (h (k AN) (a (-3 * 45) (OK 17))) = true
 := rfl
private theorem D4 : (45 : ℚ) • F 17 = j BC AN :=
 Cy 17 (by omega) 45 AN rfl DF
section
open A0 (l b z)
private def AO : A0:=b (z 0 (b (z 0 (b (z 0 (b (z 0 (b (z 0 (b (z 0 (b (z 2
 (l 2864020)) (z 0 (z 0 (z 0 (l 3128175)))))) (z 3 (l 898910)))) (z 1 (z 1 (l
 (-162599700)))))) (b (z 5 (l (-125700))) (z 2 (z 2 (l (-16132))))))) (b (z 4 (z 1 (l
 51391800))) (z 3 (z 2 (l (-50256))))))) (b (z 3 (z 3 (l (-8937)))) (z 2 (z 1 (z 1 (l
 (-1575180)))))))) (b (z 2 (b (z 5 (l 3780)) (z 2 (z 2 (l (-960)))))) (b (z 4 (z 4 (l
 3318300))) (z 3 (z 1 (z 1 (l 595080))))))
end
private theorem DG : OA (h (k AO) (a (-3 * 450) (OK 18))) = true
 := rfl
private theorem D5 : (450 : ℚ) • F 18 = j BC AO :=
 Cy 18 (by omega) 450 AO rfl DG
section
open A0 (l b z)
private def AP : A0:=b (z 0 (b (z 1 (b (z 0 (b (z 0 (b (z 0 (b (z 2 (l
 (-61370))) (z 0 (z 0 (z 0 (l 446709)))))) (z 3 (l 40375)))) (z 1 (z 1 (l (-3963210))))))
 (b (z 5 (l (-8721))) (z 2 (z 2 (l 4199)))))) (z 4 (b (z 0 (b (z 2 (l 49096)) (z 0 (z
 0 (z 0 (l (-214795))))))) (z 3 (l (-18411))))))) (z 1 (b (z 4 (z 1 (l 678300))) (z 3 (z
 2 (l 1938)))))
end
private theorem DH : OA (h (k AP) (a (-3 * 10) (OK 19))) = true
 := rfl
private theorem D6 : (10 : ℚ) • F 19 = j BC AP :=
 Cy 19 (by omega) 10 AP rfl DH
section
open A0 (l b z)
private def AQ : A0:=b (z 0 (b (z 0 (b (z 1 (b (z 0 (b (z 0 (b (z 0 (b (z 2
 (l (-39921280))) (z 0 (z 0 (z 0 (l (-102840255))))))) (z 3 (l (-27390020))))) (z 1 (z 1
 (l 2244654300))))) (b (z 5 (l 3084270)) (z 2 (z 2 (l (-4366922))))))) (z 4 (b (z 0 (b
 (z 2 (l (-6463800))) (z 0 (z 0 (z 0 (l 26178390)))))) (z 3 (l 5925150)))))) (z 1 (b (z
 4 (z 1 (l (-440256600)))) (z 3 (z 2 (l (-951216)))))))) (b (z 4 (b (z 5 (l 263340)) (z
 2 (z 2 (l 311220))))) (z 1 (b (z 3 (z 3 (l 70623))) (z 2 (z 1 (z 1 (l 23820300)))))))
end
private theorem DI : OA (h (k AQ) (a (-3 * 900) (OK 21))) = true
 := rfl
private theorem D7 : (900 : ℚ) • F 21 = j BC AQ :=
 Cy 21 (by omega) 900 AQ rfl DI
private def q : ℕ → ℕ
 | 0 => 48 | 1 => 4128 | 2 => 8208 | 3 => 12288 | 4 => 4099
 | 5 => 274 | 6=>4354 | 7=>529 | 8=>4609 | _=>784
private def BA : ℕ → ℤ
 | 0 => 1 | 1 => -3 | 2 => 3 | 3 => -1 | 4 => -1
 | 5 => 1 | 6=>2 | 7=> -2 | 8=> -1 | _=>1
private def OR : ℕ → (ℕ → A2) → A2
 | 0, _ => .z
 | n+1,f => h (OR n f) (f n)
private theorem OS (m : ℕ) (f : ℕ → A2) : ∀ n, (∀ i < n, OU m (f i)) → u s
 (OR n f) = (∑ i : Fin n, u s (f i.1)) ∧ OU m (OR n f)
 | 0, _ => ⟨by simp [OR, u], trivial⟩
 | n + 1, hw => by
   rcases OS m f n (fun i hi=>hw i (by omega)) with ⟨e1,w1⟩
   rcases Nz s m _ _ w1 (hw n (by omega)) with ⟨ea,wa⟩
   exact⟨by simp[OR,ea,e1,sum_univ_castSucc],wa⟩
private def O0 : A2:=OR 10 fun a=>OR 10 fun b=>OR 10 fun c=>OB (Ke (q
 a+K (q b)+K (K (q c)))) (BA a*BA b*BA c)
section
open A0 (l b z)
private def AH : A0:=b (z 1 (b (z 1 (b (z 1 (b (z 5 (l 3)) (b (z 2 (z 2 (l
 (-1)))) (z 0 (b (z 1 (z 1 (l 1950))) (z 0 (b (z 3 (l (-7))) (z 0 (b (z 2 (l (-8)))
 (z 0 (z 0 (z 0 (l (-477)))))))))))))) (z 4 (b (z 3 (l (-9))) (z 0 (b (z 2 (l (-36)))
 (z 0 (z 0 (z 0 (l 675)))))))))) (z 0 (z 0 (z 4 (z 4 (l (-360)))))))) (z 4 (z 4 (z 4
 (l 60))))
end
private theorem F5 {R : Type*} [CommRing R] : ∀ (L : List R), o L L.length = L.prod
 | [] => rfl
 | x :: xs => by
   simp only[length_cons,o,F2 xs (xs.length+1) (by omega),
     MR,F5 xs,List.prod_cons]
private theorem Ei {R : Type*} [CommRing R] (x0 x1 x2 y0 y1 y2 : R) (hx : x0 + x1 + x2 = 0)
 (hy : y0 + y1 + y2 = 0) :
 let u0 := x0 * x1 + x1 * x2 + x2 * x0; let w0 := x0 * x1 * x2
 let u1 := y0 * y1 + y1 * y2 + y2 * y0; let w1 := y0 * y1 * y2
 (w0 - w1) ^ 3 + u0 * (u1 - u0) ^ 2 * (w0 - w1) + w0 * (u1 - u0) ^ 3 =(x0 - y0) * (x0 - y1) * (x0 -
  y2) * ((x1 - y0) * (x1 - y1) * (x1 - y2)) *
   ((x2 - y0) * (x2 - y1) * (x2 - y2)):=by
 rw[eq_neg_of_add_eq_zero_right hx,eq_neg_of_add_eq_zero_right hy];ring1
private theorem E6 : OA (h (k AH) (a (-1620) O0)) = true
 := rfl
private def CR (f : ℕ → ℕ) : D:=∑ a:Fin 10,(BA a.1:D)*Ko s
 (f (q a.1))
private theorem E5 : CR id * CR K * CR (K ∘ K) = o (ofFn
 BT) 27:=by
 have hpf:∀ (g₁ g₂:Fin 3) (f:ℕ→ℕ),CR f=(AY g₁-AY g₂)^3 +AW g₁*(AW g₂-AW
  g₁)^2*(AY g₁-AY g₂) +AY g₁*(AW g₂-AW g₁)^3 →
  CR f=∏ i:Fin 3,∏ j:Fin 3,(w g₁ i-w g₂ j):=fun g₁ g₂ _ h=>
  h.trans (by
   simpa only[Fin.prod_univ_three,AW,AY,← MI] using Ei (w g₁ 0) (w g₁ 1)
    (w g₁ 2) (w g₂ 0) (w g₂ 1) (w g₂ 2) (AT g₁)
    (AT g₂))
 have h0:CR id=∏ i,∏ j,(w 0 i-w 1 j):=hpf 0 1 id (by
  simp only[CR,sum_univ_def,List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,
   List.sum_cons,List.sum_nil,Fin.val_zero,Fin.val_succ,id,BA,q,
   Ko,s,AW,AY,Nat.shiftRight_eq_div_pow];norm_num;ring1)
 have h1:CR K=∏ i,∏ j,(w 2 i-w 0 j):=hpf 2 0 K (by
  simp only[CR,sum_univ_def,List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,
   List.sum_cons,List.sum_nil,Fin.val_zero,Fin.val_succ,BA,q,
   K,Ko,s,AW,AY,Nat.shiftRight_eq_div_pow];norm_num;ring1)
 have h2:CR (K ∘ K)=∏ i,∏ j,(w 1 i-w 2 j):=hpf 1 2 _ (by
  simp only[CR,sum_univ_def,List.finRange_succ,List.finRange_zero,List.map_cons,List.map_nil,
   List.sum_cons,List.sum_nil,Fin.val_zero,Fin.val_succ,Function.comp_apply,BA,q,K,
   Ko,s,AW,AY,Nat.shiftRight_eq_div_pow]
  norm_num;ring1)
 rcases AZ with ⟨e,he⟩
 have hl:=F5 (ofFn BT);rw[List.length_ofFn,List.prod_ofFn] at hl
 rw[hl,← Equiv.prod_comp e BT];simp_rw[he];rw[Fintype.prod_prod_type]
 simp_rw[Fintype.prod_prod_type];rw[Fin.prod_univ_three]
 change _=((∏ i,∏ j,(w 0 i-w 1 j))*∏ i,∏ j,(w 1 i-w 2 j)) *∏ i,∏ j,(w
  2 i-w 0 j)
 rw[h0,h1,h2];ring1
private theorem F1 : u s O0 = (3 : D) * o (ofFn BT) 27 ∧
 OU 27 O0:=by
 have hkf:W 10 (fun a=>
  ble (q a+1) 16777216&&beq (Kg (q a)) 9)=true:=rfl
 have htr:∀ a<10,∀ b<10,∀ c<10,
  let k:=q a+K (q b)+K (K (q c))
  k<16777216∧Kg k=27∧Ko s k=Ko s (q a) *Ko s (K (q
   b))*Ko s (K (K (q c))) ∧
   K k=q c+K (q a)+K (K (q b)):=fun a ha b hb c hc=>by
  have hk:∀ i<10,q i<16777216∧Kg (q i)=9:=fun i hi=>by
   rcases LG.1 (A4 hkf i hi) with ⟨h1,h2⟩;exact⟨LF.1 h1,Nat.beq_eq.mp h2⟩
  rcases hk a ha with ⟨la,da⟩;rcases hk b hb with ⟨lb,db⟩;rcases hk c hc with ⟨lc,dc⟩
  have lb1:=Kt _ lb;have db1:=(Kl _ lb).trans db
  have lc1:=Kt _ lc;have lc2:=Kt _ lc1
  have dc2:=(Kl _ lc1).trans ((Kl _ lc).trans dc)
  rcases Kp s _ _ la lb1 (by omega) with ⟨m1,l1,d1⟩
  rcases Kp s _ _ l1 lc2 (by omega) with ⟨m2,l2,d2⟩
  have ra:∀ x y,Kg x+Kg y≤27→K (x+y)=K x+K y:=fun x y h=>by
   rw[Kk,Kk] at h
   have c1:=(Kc x y (by omega)).2.2.1
   simp only[K,Nat.shiftRight_eq_div_pow,c1,show (x+y)%256=x%256+y%256 by
    omega];ring1
  exact⟨l2,by omega,by rw[m2,m1],by
   rw[ra _ _ (by omega),ra _ _ (by omega),Kv _ lc];ring1⟩
 have hcl:∀ a<10,∀ b<10,∀ c<10,
  let k:=q a+K (q b)+K (K (q c));let v:=BA a*BA b*BA c
  u s (OB (Ke k) v)=(v:D)*Kq s k ∧
   OU 27 (OB (Ke k) v):=fun a ha b hb c hc=>by
  rcases htr a ha b hb c hc with ⟨lk,dk,_,_⟩
  dsimp only;set kc:=Ke _;set v:=BA a*BA b*BA c
  have hl:OB kc v=if v=0 then .z else .l kc v:= by rcases v with (_ | _) | _<;>rfl
  rw[hl];split_ifs with hv
  · exact⟨by simp[hv,u],trivial⟩
  · exact⟨by dsimp[u];rw[Kr _ _ lk],Kf _ lk,
     (Kj _ lk).trans_le dk.le⟩
 have h3:∀ (n:ℕ) (F:ℕ→ℕ→ℕ→A2),(∀ a<n,∀ b<n,∀ c<n,OU 27 (F a b c)) →
  u s (OR n fun a=>OR n fun b=>OR n (F a b)) =(∑ a:Fin n,∑ b:Fin n,∑ c:Fin
   n,u s (F a.1 b.1 c.1)) ∧
  OU 27 (OR n fun a=>OR n fun b=>OR n (F a b)):=fun n F hF=>by
  have s3:=fun a ha b hb=>OS 27 (F a b) n (hF a ha b hb)
  have s2:=fun a ha=>
   OS 27 (fun b=>OR n (F a b)) n fun b hb=>(s3 a ha b hb).2
  rcases OS 27 (fun a=>OR n fun b=>OR n (F a b)) n
   fun a ha=>(s2 a ha).2 with ⟨e1,hw⟩
  exact⟨e1.trans (V rfl fun a _=>(s2 a.1 a.2).1.trans (V rfl fun b _=>(s3 a.1 a.2 b.1 b.2).1)),
   hw⟩
 have s1:=h3 10 (fun a b c=>OB (Ke (q a+K (q b) +K (K (q c))))
  (BA a*BA b*BA c)) fun a ha b hb c hc=>(hcl a ha b hb c hc).2
 refine⟨s1.1.trans ?_,s1.2⟩
 let gm (a b c:Fin 10):D:=((BA a.1*BA b.1*BA c.1:ℤ):D) *
  (Ko s (q a.1)*Ko s (K (q b.1)) *Ko s (K (K
   (q c.1))))
 have hgm:(∑ a,∑ b,∑ c,gm a b c)=o (ofFn BT) 27:= by
  rw[← E5];symm;dsimp only[CR,gm,id,Function.comp_apply];rw[MI,El]
  refine V rfl fun a _=> ?_;rw[El,EI]
  refine V rfl fun b _=> ?_;rw[EI,EI]
  exact V rfl fun c _=>by push_cast;ring1
 have hrot:∀ G:Fin 10→Fin 10→Fin 10→ D,
  (∑ a,∑ b,∑ c,G c a b)=∑ a,∑ b,∑ c,G a b c:=fun _=>by
  conv_rhs=>rw[Finset.sum_comm];arg 2;ext b;rw[Finset.sum_comm]
 have hrot2:(∑ a,∑ b,∑ c,gm b c a)=∑ a,∑ b,∑ c,gm a b c:=
  (hrot fun a b c=>gm c a b).trans (hrot gm)
 trans (∑ a:Fin 10,∑ b:Fin 10,∑ c:Fin 10,(gm a b c+gm c a b+gm b c a))
 · refine V rfl fun a _=>V rfl fun b _=>
    V rfl fun c _=>by
     rw[(hcl a.1 a.2 b.1 b.2 c.1 c.2).1];unfold Kq
     rw[(htr a.1 a.2 b.1 b.2 c.1 c.2).2.2.2,(htr c.1 c.2 a.1 a.2 b.1 b.2).2.2.2,(htr a.1 a.2 b.1
      b.2 c.1 c.2).2.2.1,(htr c.1 c.2 a.1 a.2 b.1 b.2).2.2.1,
      (htr b.1 b.2 c.1 c.2 a.1 a.2).2.2.1];dsimp only[gm];push_cast;ring1
 · simp_rw[M7];rw[hrot gm,hrot2,hgm];ring1
private theorem E4 : (1620 : ℚ) • o (ofFn BT) 27 = j BC AH:=by
 have hhe:Hr 27 AH=true:=rfl;rcases Hq 27 AH le_rfl hhe with ⟨ef,wf⟩
 rcases F1 with ⟨ez,wz⟩;rcases OQ s 27 (-1620) O0 wz with ⟨es,ws⟩
 have h0:(3:D)*j BC AH +((-1620:ℤ):D)*((3:D)*o (ofFn
  BT) 27)=0:=
  (LU (· + ·) ef (es.trans (LS _ ez))).symm.trans
   ((Nz s 27 (k AH) (a (-1620) O0) wf ws).1.symm.trans
    (O1 (t:=h (k AH) (a (-1620) O0)) s
    E6))
 refine LJ ((smul_eq_zero.mp (show (3:ℚ)•((1620:ℚ) •o (ofFn BT) 27-j BC
  AH)=0 from ?_)).resolve_left
  (by norm_num))
 simp only[Algebra.smul_def,map_ofNat];push_cast at h0;linear_combination -h0
private def C5 (a s : ℕ) : ℤ:=
 if beq a 0 then (if beq s 6 then 3 else 0)
 else (if beq s 6 then 1 else 0)-BV (a-1) s
private theorem Dl {α : Type} (S : Finset α) (g : α → D) (x :
 I.weylGroup →₀ ℚ) : (∑ a ∈ S, g a).1 x = ∑ a ∈ S, (g a).1 x:=by
 classical
 induction S using Finset.induction_on with
 | empty => rfl
 | insert a s ha ih => rw[sum_insert ha,sum_insert ha,← ih];rfl
private theorem EZ (a b : ℚ) (d : ℕ) : ∑ m : Fin 27, (a • A + b • BT m) ^ d = ∑ k ∈
 range (d + 1), ((d.choose k : ℚ) * a ^ (d - k) * b ^ k) • (A ^ (d - k) * F k):=by
 have h1:∀ m:Fin 27,(a•A+b•BT m)^d=∑ k∈range (d+1),
  ((d.choose k:ℚ)*a^(d-k)*b^k)•(A^(d-k)*(BT m)^k):=fun m=>by
  rw[MP,add_pow];refine V rfl fun k _=> ?_
  simp only[Algebra.smul_def,map_mul,map_pow,map_natCast];ring1
 simp_rw[h1];rw[Finset.sum_comm];exact V rfl fun k _=>by
  rw[← M8];exact LS (_• ·) (EI univ _ _).symm
section
open U (b l)
private def B4 : U ℕ:=b (b (b (b (b (b (l 0) (l 44)) (l 20)) (b (l 10) (l
 30))) (b (b (l 4) (l 24)) (b (l 15) (l 37)))) (b (b (b (b (l 2) (l 51)) (l 22)) (b
 (l 12) (l 34))) (b (b (l 8) (l 28)) (b (l 17) (l 40))))) (b (b (b (b (b (l 1) (l
 48)) (l 21)) (b (l 11) (l 32))) (b (b (l 5) (l 27)) (b (l 16) (l 39)))) (b (b (b (b
 (l 3) (l 54)) (l 23)) (b (l 14) (l 35))) (b (b (l 9) (l 29)) (b (l 18) (l 43)))))
end
section
open U (b l)
private def CM : U ℕ := b (b (b (b (b (l 302489925669530741309472) (l
 580200158393564287117962)) (b (l 308362444511104599626244) (l 931178621870900053233331))) (b
 (b (l 493932688019527412385922) (l 736154016235117756398158)) (l 991299896553586296331719)))
 (b (b (b (l 341487532753873617912897) (l 620379906267559446098540)) (b (l
 612070325354430978594533) (l 1012754848445255147936566))) (b (b (l 722009566080271958478083)
 (l 889817523238174219551408)) (l 653468389428616597644040)))) (b (b (b (b (l
 756243296999577336742176) (l 656977128490056688447051)) (b (l 837783639983883304637733) (l
 933542256163414479819572))) (b (b (l 268182372413154934655458) (l 775151264157424777117359))
 (l 841329021282729528238408))) (b (b (b (l 116511474763848180172129) (l
 659377513316683523700301)) (l 499804487411095191558694)) (b (b (l 534075111185745225453219)
 (l 1004446853117264989603633)) (l 692428994833279493023369))))
end
private def CL (t : ℕ) : ℕ := (CM.z (t / 8) / 1024 ^ (t % 8)) % 1024
private def B5 (t s : ℕ) : ℤ := 3 * DU s (L (B4.z t))
private def DL (d : ℕ) : D:=∑ t:Fin 36,(C2 (T (B5 t.1)))^d
private def CJ (v : ℕ → ℤ) : ℕ:=(v 0/3+2).toNat+(v 1/3+2).toNat*8+(v 2/3+2).toNat*64 +(v
 3/3+2).toNat*512+(v 4/3+2).toNat*4096+(v 5/3+2).toNat*32768 +(v 6+7).toNat*262144
private def OT : ℕ → (ℕ → A2) → ℕ → ℕ → A2
 | _, _, _, 0 => .z
 | _,f,o,1 => f o
 | 0,f,o,_ => f o
 | d+1,f,o,n => let m:=n/2;h (OT d f o m) (OT d f (o+m) (n-m))
private def AA {α : Type} : ℕ → (ℕ → α) → ℕ → ℕ → U α
 | 0, f, o, _ => .l (f o)
 | d+1,f,o,st => .b (AA d f o (2*st)) (AA d f (o+st) (2*st))
private def Af (n : ℕ) (vf : ℕ → ℕ → ℤ) : A2:=
 OT 10 (fun a=>
  let z:ℤ:=((a+1:ℕ):ℤ)
  I2 (CJ (vf a)) fun kp=>
   I2 (CJ fun s=> -vf a s) fun kn=>O6 kn (-z) (OB kp z)) 0 n
private def C9 (mp : A2) (n : ℕ) (vf : ℕ → ℕ → ℤ) (s a : ℕ) : Bool:=
 let rv:ℕ→ℤ:=fun c=>vf a c-vf a s*Ap s c
 let cd:=O4 (CJ rv) mp
 let eps:ℤ:=if LV cd (cd.natAbs:ℤ) then 1 else -1
 let b:=cd.natAbs-1
 !(LV cd 0)&&ble (b+1) n&&W 7 fun c=>LV (rv c) (eps*vf b c)
private def C8 (mp : A2) (n : ℕ) (vf : ℕ → ℕ → ℤ) (s o cnt : ℕ) : Bool:=W cnt
 fun i=>C9 mp n vf s (o+i)
private theorem ES (mp : A2) (n : ℕ) (vf : ℕ → ℕ → ℤ) (r : ℕ) (hr : 1 ≤ r)
 (hnz : ∀ a < n, O4 (CJ (vf a)) mp = ((a + 1 : ℕ) : ℤ) ∧ O4 (CJ fun c => -vf a c)
 mp = -((a + 1 : ℕ) : ℤ)) (hck : ∀ s < 7, ∀ a < n, C9 mp n vf s a = true) : ∑ a : Fin n,
 (C2 (T (vf a.1))) ^ (2 * r) = 0:=by
 let f:Fin n→Dual ℚ (Fin 7→ℚ):=fun a=>T (vf a.1)
 have hinv:∀ j:Z.support,∃ σ:Perm (Fin n),∃ ε:Fin n→ℤ,(∀ a,ε a=1∨ε a= -1) ∧
   ∀ a,IF I j.1 (f a)=(ε a:ℚ)•f (σ a):= by
  intro j;rcases mem_map.mp j.2 with ⟨s,_,hs⟩;change G s=j.1 at hs
  have hrow:∀ a:Fin n,
   let rv:ℕ→ℤ:=fun c=>vf a.1 c-vf a.1 s.1*Ap s.1 c
   let cd:=O4 (CJ rv) mp
   cd≠0∧cd.natAbs-1<n ∧
    ∀ c<7,rv c=(if LV cd (cd.natAbs:ℤ) then (1:ℤ) else -1) *
     vf (cd.natAbs-1) c:=fun a=>by
   have h0:=hck s.1 s.2 a.1 a.2;rcases LG.1 h0 with ⟨h02,hc7⟩;rcases LG.1 h02 with ⟨hnz0,hlt0⟩
   exact⟨fun e=>by simp[e,LV] at hnz0,LF.1 hlt0,
                   fun c hc=>(LW _ _).mp (A4 hc7 c hc)⟩
  let σf:Fin n→Fin n:=fun a=>⟨_,(hrow a).2.1⟩
  let εf:Fin n→ℤ:=fun a=>
   if LV (O4 (CJ fun c=>vf a.1 c-vf a.1 s.1*Ap s.1 c) mp)
    ((O4 (CJ fun c=>vf a.1 c-vf a.1 s.1*Ap s.1 c) mp).natAbs:ℤ)
   then 1 else -1
  have hε:∀ a,εf a=1∨εf a= -1:=fun a=>by dsimp only[εf];split_ifs<;>simp
  have hrf:∀ a,IF I j.1 (f a)=(εf a:ℚ)•f (σf a):=fun a=>by
   rw[← hs];dsimp only[f];rw[B0,← B1]
   exact Az fun c=>by
    rw[y,y];exact LS (Int.cast (R:=ℚ)) ((hrow a).2.2 c.1 c.2)
  have hinj:Injective σf:=fun a1 a2 he=>by
   by_contra hne
   have hss:Ap s.1 s.1=2:= by
    rcases (show s.1=0∨s.1=1∨s.1=2∨s.1=3∨s.1=4∨s.1=5∨s.1=6
     by omega)
     with h | h | h | h | h | h | h<;>(rw[h];rfl)
   have hbk:∀ (a:Fin n) (c:ℕ),c<7 →
    vf a.1 c=εf a*(vf (σf a).1 c-vf (σf a).1 s.1*Ap s.1 c):=fun a c hc=>by
    have h1:=(hrow a).2.2 c hc;have h2:=(hrow a).2.2 s.1 s.2
    change vf a.1 c-vf a.1 s.1*Ap s.1 c=εf a*vf (σf a).1 c at h1
    change vf a.1 s.1-vf a.1 s.1*Ap s.1 s.1=εf a*vf (σf a).1 s.1 at h2;rw[hss] at h2
    have h2':=LS (· *Ap s.1 c) h2
    rcases hε a with h3 | h3<;>(rw[h3] at h1 h2' ⊢;linear_combination h1-h2')
   have hrel:∀ c<7,vf a1.1 c=(εf a1*εf a2)*vf a2.1 c:=fun c hc=>by
    have b1:=hbk a1 c hc;have b2:=hbk a2 c hc;rw[he] at b1
    rcases hε a1 with h1 | h1<;>rcases hε a2 with h2 | h2<;>
     (rw[h1] at b1 ⊢;rw[h2] at b2 ⊢
      simp only[MK,mul_neg,ML,neg_one_mul,neg_neg] at b1 b2 ⊢;linarith)
   have hpeq:CJ (vf a1.1) =
    CJ (fun c=>(εf a1*εf a2)*vf a2.1 c):= by
    unfold CJ
    rw[hrel 0 (by omega),hrel 1 (by omega),hrel 2 (by omega),hrel 3 (by omega),
     hrel 4 (by omega),hrel 5 (by omega),hrel 6 (by omega)]
   rcases hnz a1.1 a1.2 with ⟨g1,_⟩;rcases hnz a2.1 a2.2 with ⟨g2p,g2n⟩
   have hmul:εf a1*εf a2=1∨εf a1*εf a2= -1:= by
    rcases hε a1 with h1 | h1<;>rcases hε a2 with h2 | h2<;>simp[h1,h2]
   rcases hmul with hm1 | hm1
   · simp only[hm1,ML] at hpeq;rw[hpeq,g2p] at g1;exact hne (LB (by omega))
   · simp only[hm1,neg_one_mul] at hpeq;rw[hpeq,g2n] at g1;omega
  let σ:=ofBijective σf ((bijective_iff_injective_and_card σf).mpr ⟨hinj,rfl⟩)
  exact⟨σ,εf,hε,fun a=>by simpa[σ,ofBijective_apply] using hrf a⟩
 apply LD;apply LinearMap.ext;intro x
 exact(Dl univ (fun a=>(C2 (f a))^(2*r)) x).trans (A9
  Z f hinv hr x)
private def C6 (a s : ℕ) : ℤ:=
 if ble (a+1) 36 then B5 a s
 else (if beq s 6 then 2 else 0)+BV (a-36) s
private def C7 (mp : A2) (n : ℕ) (vf : ℕ → ℕ → ℤ) : Bool:=
 W n (fun a=>let z:ℤ:=((a+1:ℕ):ℤ)
  LV (O4 (CJ (vf a)) mp) z&&LV (O4 (CJ fun c=> -vf a c) mp) (-z)) &&
 W 7 fun s=>C8 mp n vf s 0 n
private theorem EN (mp : A2) (n : ℕ) (vf : ℕ → ℕ → ℤ) {r : ℕ} (hr : 1 ≤ r) (hok :
 C7 mp n vf = true) : ∑ a : Fin n, (C2 (T (vf a.1))) ^ (2 * r) = 0:=by
 rcases LG.1 hok with ⟨hid,hck⟩
 refine ES mp n vf r hr (fun a ha=> ?_)
  fun s hs a ha=>by simpa using A4 (A4 hck s hs) a ha
 rcases LG.1 (A4 hid a ha) with ⟨h1,h2⟩;exact⟨(LW _ _).mp h1,(LW _ _).mp h2⟩
private theorem Dz (v : ℕ → ℤ) (a : ℤ) (w : ℕ → ℤ) (eps : ℤ) (h : ∀ s : Fin 7, v s.1 = (if
 beq s.1 6 then a else 0) + eps * w s.1) : C2 (T v) = (a : ℚ) • A + (eps : ℚ) • C2
 (T w):=by
 unfold A;rw[← M9,← M9,← MB,C1,← B1,← B1,
  ← Ay]
 refine LS C2 (Az fun s=> ?_)
 simp only[y,h s];split_ifs<;>(push_cast;ring1)
private theorem EQ {r : ℕ} (hr : 1 ≤ r) : ((3 : ℚ) ^ (2 * r)) • A ^ (2 * r) + ∑ k ∈
 range (2 * r + 1), (((2 * r).choose k : ℚ) * (-1 : ℚ) ^ k) • (A ^ (2 * r - k) * F k) = 0:=by
 have hok:(let mp:=Af 28 C5;C7 mp 28 C5)=true:=rfl
 have hsum:=EN _ 28 C5 hr hok
 rw[sum_univ_succ,Dz _ 3 (fun _=>0) 0 (fun s=>by simp[C5]),
  Int.cast_zero,zero_smul,add_zero,Int.cast_ofNat,smul_pow] at hsum
 have hm:∀ m:Fin 27,C2 (T (C5 m.succ.1)) =
  (1:ℚ)•A+(-1:ℚ)•BT m:=fun m=>
  Dz _ 1 (BV m.1) (-1) fun s=>by simp[C5,MS]
 simp_rw[hm,EZ,one_pow,mul_one] at hsum;exact hsum
private theorem EP {r : ℕ} (hr : 1 ≤ r) : DL (2 * r) + ∑ j ∈ range (2 * r + 1), (((2 *
 r).choose j : ℚ) * (2 : ℚ) ^ (2 * r - j)) • (A ^ (2 * r - j) * F j) = 0:=by
 have hok:(let mp:=Af 63 C6;C7 mp 63 C6)=true:=rfl
 have hsum:=EN _ 63 C6 hr hok
 rw[show (63:ℕ)=36+27 from rfl,sum_univ_add] at hsum
 have h1:(∑ t:Fin 36,(C2 (T (C6 (Fin.castAdd 27 t).1)))^(2*r)) =
  DL (2*r):=V rfl fun t _=>by
  have :C6 t.1=B5 t.1:=funext fun s=>by
   simp[C6,Nat.ble_eq.mpr t.2]
  simp[this]
 have h2:∀ m:Fin 27,C2 (T (C6 (Fin.natAdd 36 m).1)) =
  (2:ℚ)•A+(1:ℚ)•BT m:=fun m=>
  Dz _ 2 (BV m.1) 1 fun s=>by
   have hf:ble (36+m.1+1) 36=false:=
    LH.2 fun h=>by have :=LF.1 h;omega
   simp[C6,hf]
 rw[h1] at hsum;simp_rw[h2,EZ,one_pow,mul_one] at hsum;exact hsum
private def C4 (a s : ℕ) : ℤ:=
 if ble (a+1) 36 then (if beq s 6 then 3 else 0)+B5 a s
 else if ble (a+1) 72 then (if beq s 6 then 3 else 0)-B5 (a-36) s
 else
  let p:=CL (a-72)
  (if beq s 6 then 1 else 0)+BV (p%32) s+BV (p/32) s
private def Lg (z : ℤ) : ℤ:=
 if LV z 0 then 0 else if LV z 1 then 1 else if LV z (-1) then -1
 else if LV z 2 then 2 else if LV z (-2) then -2
 else if LV z 3 then 3 else if LV z (-3) then -3 else z
private theorem Lh (z : ℤ) : Lg z = z:=by
 unfold Lg;split_ifs with h0 h1 h2 h3 h4 h5 h6
 exacts [((LW _ _).mp h0).symm,((LW _ _).mp h1).symm,((LW _ _).mp h2).symm,((LW
  _ _).mp h3).symm,((LW _ _).mp h4).symm,((LW _ _).mp h5).symm,((LW _ _).mp
  h6).symm,rfl]
private def Dc : U (U ℤ) :=AA 9 (fun a => AA 3 (fun s => Lg (C4 a s)) 0
 1) 0 1
private def CB : U (ℕ × ℕ) :=
 let vt := Dc
 AA 9 (fun a=>
  let va:=vt.z a
  I2 (CJ va.z) fun kp=>
   I2 (CJ fun s=> -va.z s) fun kn=>(kp,kn)) 0 1
private def BZ : A2:=
 let pk:=CB
 OT 9 (fun a=>
  let z:ℤ:=((a+1:ℕ):ℤ);let p:=pk.z a
  O6 p.2 (-z) (OB p.1 z)) 0 288
private theorem EE :
 (let mp := BZ; let pk := CB
  W 18 fun q => W 16 fun r =>
   let k := 16 * q + r; let z : ℤ := ((k + 1 : ℕ) : ℤ); let p := pk.z k
   LV (O4 p.1 mp) z && LV (O4 p.2 mp) (-z)) = true := rfl
private theorem EG : (W 2 fun s => W 18 fun q =>
 C8 BZ 288 (fun a c => (Dc.z a).z c) s (16 * q) 16) = true := rfl
private theorem EG' : (W 2 fun s => W 18 fun q =>
 C8 BZ 288 (fun a c => (Dc.z a).z c) (s + 2) (16 * q) 16) = true := rfl
private theorem EH : (W 2 fun s => W 18 fun q =>
 C8 BZ 288 (fun a c => (Dc.z a).z c) (s + 4) (16 * q) 16) = true := rfl
private theorem EH' : (W 18 fun q =>
 C8 BZ 288 (fun a c => (Dc.z a).z c) 6 (16 * q) 16) = true := rfl
private theorem AB {α : Type} : ∀ (d : ℕ) (f : ℕ → α) (o st k : ℕ), k < 2 ^ d → (AA d f o
 st).z k = f (o + st * k)
 | 0, _, _, _, 0, _ => by simp [AA, U.z]
 | d + 1, f, o, st, k, hk => by
   have hlt:k/2<2^d:= by rw[MT] at hk;omega
   unfold AA U.z;rcases LP k with h0 | h1
   · simp only[h0,show beq 0 1=false from rfl,Bool.cond_false,
       AB d f o (2*st) (k/2) hlt]
     exact LS f (by
       calc o+2*st*(k/2)=o+st*(2*(k/2)):= by ring1
         _=o+st*k:=LS (fun x=>o+st*x) (by omega))
   · simp only[h1,show beq 1 1=true from rfl,Bool.cond_true,
       AB d f (o+st) (2*st) (k/2) hlt]
     exact LS f (by
       calc o+st+2*st*(k/2)=o+st*(2*(k/2)+1):= by ring1
         _=o+st*k:=LS (fun x=>o+st*x) (by omega))
private theorem A3 {n : ℕ} {f : ℕ → Bool} (h : ∀ k < n, f k = true) : W n f =
 true:=by
 induction n with
 | zero => rfl
 | succ n ih =>
   simp[W,h n (Nat.lt_succ_self n),ih fun k hk=>h k (Nat.lt_succ_of_lt hk)]
private theorem Dd (m : ℕ) (hm : m < 288) (c : ℕ) (hc : c < 7) : (Dc.z m).z c =
 C4 m c:=by
 unfold Dc;rw[AB 9 _ 0 1 m (by omega),AB 3 _ 0 1 c (by omega)]
 simp only[Nat.zero_add,Nat.one_mul,Lh]
private theorem CK (u v : ℕ → ℤ) (h : ∀ c < 7, u c = v c) : CJ u = CJ v:=by
 unfold CJ;simp only[h 0 (by omega),h 1 (by omega),h 2 (by omega),
  h 3 (by omega),h 4 (by omega),h 5 (by omega),h 6 (by omega)]
private theorem ED (a : ℕ) (ha : a < 288) : O4 (CJ (C4 a)) BZ =
 ((a + 1 : ℕ) : ℤ) ∧ O4 (CJ fun c => -C4 a c) BZ = -((a + 1 : ℕ) : ℤ):=by
 have hnf:∀ (k:ℕ) (f:ℕ→ℕ×ℕ),I2 k f=f k:=I3
 have hpk:CB.z a =
  (CJ (C4 a),CJ fun c=> -C4 a c):= by
  unfold CB;rw[AB 9 _ 0 1 a (by omega)]
  simp only[ML,MR,hnf,
   CK _ _ (fun c hc=>Dd a ha c hc),
   CK _ _ (fun c hc=>LS Neg.neg (Dd a ha c hc))]
 have h0:=A4 (A4 EE (a/16) (by omega)) (a%16) (by omega)
 dsimp only at h0
 rw[show 16*(a/16)+a%16=a by omega,hpk] at h0
 rcases LG.1 h0 with ⟨h1,h2⟩;exact⟨(LW _ _).mp h1,(LW _ _).mp h2⟩
private theorem EF (s : ℕ) (hs : s < 7) (a : ℕ) (ha : a < 288) : C9 BZ
 288 C4 s a = true:=by
 have h0:C8 BZ (288:ℕ) (fun x c=>(Dc.z x).z c) s
  (16*(a/16)) 16=true:= by
  have hq : a / 16 < 18 := by omega
  rcases (show s<2∨s-2<2∧s-2+2=s∨s-4<2∧s-4+4=s∨s=6 by omega) with h|⟨h,e⟩|⟨h,e⟩|rfl
  · exact A4 (A4 EG s h) (a/16) hq
  exacts [e ▸ A4 (A4 EG' (s-2) h) (a/16) hq, e ▸ A4 (A4 EH (s-4) h) (a/16) hq, A4 EH' (a/16) hq]
 have h0':C9 BZ 288 (fun x c=>(Dc.z x).z c) s
  (16*(a/16)+a%16)=true:=A4 h0 (a%16) (by omega)
 rw[show 16*(a/16)+a%16=a by omega] at h0'
 unfold C9 at h0' ⊢
 have hr7:∀ c<7,(Dc.z a).z c-(Dc.z a).z s*Ap s c =
  C4 a c-C4 a s*Ap s c:=fun c hc=>by
  rw[Dd a ha c hc,Dd a ha s hs]
 have hpk:=CK _ _ hr7;dsimp only at h0';rw[hpk] at h0';rcases LG.1 h0' with ⟨h12,h3⟩
 rcases LG.1 h12 with ⟨h1,h2⟩
 have hb:(O4 (CJ fun c=>
  C4 a c-C4 a s*Ap s c) BZ).natAbs-1<288:= by
  have :=LF.1 h2;omega
 refine LG.2 ⟨LG.2 ⟨h1,h2⟩,A3 fun c hc=> ?_⟩
 have hc0:=A4 h3 c hc;rwa [hr7 c hc,Dd _ hb c hc] at hc0
private def BU : U (U ℤ) := AA 5 (fun i => AA 3 (BV i) 0 1) 0 1
private def CP : A2:=
 let lv:=BU;let vt:=Dc
 h (OT 6 (fun c=>
  I2 (CJ fun s=>(if beq s 6 then 1 else 0)-(lv.z c).z s) fun k=>
   OB k (-((c+1:ℕ):ℤ))) 0 27)
  (OT 9 (fun t=>
   I2 (CJ (vt.z (72+t)).z) fun k=>OB k ((t+1:ℕ):ℤ)) 0 216)
private def CO : U ℤ:=
 let pm:=CP;let lv:=BU
 AA 10 (fun idx=>
  let i:=idx/27;let j:=idx%27
  if ble 27 i || beq i j then 0
  else
   let li:=lv.z i;let lj:=lv.z j
   I2 (CJ fun s=>(if beq s 6 then 1 else 0)+li.z s+lj.z s) fun k=>
    O4 k pm) 0 1
private def CN (i j : ℕ) : ℤ:=
 if beq i j then 0 else CO.z (27*i+j)
private theorem EU : (let pc := CO; let lv := BU; let vt := Dc
 W 27 fun i => W 27 fun j =>
  if beq i j then true
  else
   let c := pc.z (27 * i + j); let li := lv.z i; let lj := lv.z j
   !(LV c 0) &&
    if LV c (c.natAbs : ℤ) then
     ble c.natAbs 216 && (let w := vt.z (72 + c.natAbs - 1)
      W 7 fun s =>
       LV ((if beq s 6 then 1 else 0) + li.z s + lj.z s) (w.z s))
    else
     ble c.natAbs 27 && (let w := lv.z (c.natAbs - 1)
      W 7 fun s => LV ((if beq s 6 then 1 else 0) + li.z s + lj.z s)
       ((if beq s 6 then 1 else 0) - w.z s))) = true := rfl
section
open U (b l)
private def Bx : U ℕ := b (b (b (b (b (l 797957429182284) (l 434831722483457)) (b
 (l 580041416875842) (l 253201679386144))) (b (b (l 720950773163845) (l 430429311699617)) (b
 (l 507437041459008) (l 0)))) (b (b (b (l 725354225119048) (l 432630484634337)) (b (l
 543755318533953) (l 180529557472640))) (b (b (l 650478882660163) (l 359991814458016)) (b (l
 471117820825346) (l 0))))) (b (b (b (b (l 761672470673226) (l 398479085670144)) (b (l
 647177123402531) (l 252100993254880))) (b (b (l 652681130319684) (l 325840317056704)) (b (l
 506368698815265) (l 0)))) (b (b (b (l 723153020823366) (l 362192987359968)) (b (l
 576739657618210) (l 0))) (b (b (l 717649013906213) (l 289554283693664)) (b (l
 504135282201376) (l 0)))))
end
private theorem EY : (let pc := CO
 W 12 fun q => W 18 fun r =>
  let t := 18 * q + r
  let p := CL t; let i := p % 32; let j := p / 32; let w : ℤ := ((t + 1 : ℕ) : ℤ)
  ble (i + 1) j && ble (j + 1) 27 &&
  LV (pc.z (27 * i + j)) w && LV (pc.z (27 * j + i)) w) = true := rfl
private theorem EX : (let pc := CO
 W 27 fun c =>
  let pk := Bx.z c; let w : ℤ := -((c + 1 : ℕ) : ℤ)
  W 5 fun k =>
   let p := (pk / 1024 ^ k) % 1024; let i := p % 32; let j := p / 32
   ble (i + 1) j && ble (j + 1) 27 &&
   LV (pc.z (27 * i + j)) w && LV (pc.z (27 * j + i)) w &&
   W k fun l => !(beq p ((pk / 1024 ^ l) % 1024))) = true := rfl
private theorem ET : (∀ t < 216, (univ.filter fun q : Fin 27 × Fin 27 => CN
 q.1.1 q.2.1 = ((t + 1 : ℕ) : ℤ)).card = 2) ∧ (∀ c < 27, (univ.filter fun q : Fin 27 × Fin 27 =>
 CN q.1.1 q.2.1 = -((c + 1 : ℕ) : ℤ)).card = 10):=by
 classical
 let U:Finset (Fin 27×Fin 27):=univ.filter fun q=>q.1≠q.2
 let fb (w:ℤ):Finset (Fin 27×Fin 27):=
  univ.filter fun q=>CN q.1.1 q.2.1=w
 have hpc:∀ {i j:ℕ} {w:ℤ},i≠j →
  LV (CO.z (27*i+j)) w=true→ CN i j=w:=fun hne hz=>by
  simp only[CN,I1 hne,false_eq_true,↓reduceIte];exact(LW _ _).mp hz
 have hge2:∀ t:Fin 216,2≤(fb ((t.1+1:ℕ):ℤ)).card:=fun t=>by
  have h:(let p:=CL t.1;let i:=p%32;let j:=p/32
   let w:ℤ:=((t.1+1:ℕ):ℤ)
   ble (i+1) j&&ble (j+1) 27 &&
   LV (CO.z (27*i+j)) w&&LV (CO.z (27*j+i)) w) =
   true:= by
   simpa only[LR] using
    A4 (A4 EY (t.1/18) (by omega)) (t.1%18) (by omega)
  simp only[LG,LF] at h;rcases h with ⟨⟨⟨h1,h2⟩,hij⟩,hji⟩
  let a:Fin 27:=⟨CL t.1%32,lt_trans h1 h2⟩;let b:Fin 27:=⟨_,h2⟩
  have hne:(a,b)≠(b,a):=fun e=>(ne_of_lt h1) (LS (fun x=>x.1.1) e)
  rw[← card_pair hne];refine card_le_card fun x hx=> ?_
  rcases mem_insert.mp hx with rfl | hx
  · exact LK.2 ⟨mem_univ _,hpc (ne_of_lt h1) hij⟩
  · rw[mem_singleton.mp hx]
    exact LK.2 ⟨mem_univ _,hpc (ne_of_gt h1) hji⟩
 have hge10:∀ c:Fin 27,10≤(fb (-((c.1+1:ℕ):ℤ))).card:=fun c=>by
  let pr (k:Fin 5):ℕ:=(Bx.z c.1/1024^k.1)%1024
  have hk:∀ k:Fin 5,pr k%32<pr k/32∧pr k/32<27 ∧CN (pr k%32) (pr k/32)= -((c.1+1:ℕ):ℤ) ∧
   CN (pr k/32) (pr k%32)= -((c.1+1:ℕ):ℤ) ∧
   ∀ l:Fin 5,l.1<k.1→ pr k≠pr l:=fun k=>by
   have h:=A4 (A4 EX c.1 c.2) k.1 k.2;simp only[LG,LF] at h
   rcases h with ⟨⟨⟨⟨h1,h2⟩,hij⟩,hji⟩,hdl⟩
   exact⟨h1,h2,hpc (ne_of_lt h1) hij,hpc (ne_of_gt h1) hji,fun l hl e=>by
    have hbl:=A4 hdl l.1 hl;change (!(pr k).beq (pr l))=true at hbl
    simp[e] at hbl⟩
  let g:Fin 5×Bool→Fin 27×Fin 27:=fun ⟨k,fl⟩=>
   cond fl (⟨pr k/32,(hk k).2.1⟩,⟨pr k%32,(hk k).1.trans (hk k).2.1⟩) (⟨pr k%32,(hk k).1.trans (hk
    k).2.1⟩,⟨pr k/32,(hk k).2.1⟩)
  have hgi:Injective g:=fun ⟨k₁,f₁⟩ ⟨k₂,f₂⟩ he=>by
   have :=(hk k₁).1;have :=(hk k₂).1
   have hp:pr k₁=pr k₂:= by
    cases f₁<;>cases f₂<;>
     simp only[g,Bool.cond_true,Bool.cond_false,Prod.mk.injEq,Fin.mk.injEq] at he<;>
     omega
   have hke:k₁=k₂:= by
    rcases lt_trichotomy k₁.1 k₂.1 with h | h | h
    · exact False.elim ((hk k₂).2.2.2.2 k₁ h hp.symm)
    · exact LB h
    · exact False.elim ((hk k₁).2.2.2.2 k₂ h hp)
   subst hke;cases f₁<;>cases f₂
   · rfl
   · simp only[g,Bool.cond_true,Bool.cond_false,Prod.mk.injEq,Fin.mk.injEq] at he;omega
   · simp only[g,Bool.cond_true,Bool.cond_false,Prod.mk.injEq,Fin.mk.injEq] at he;omega
   · rfl
  have hle:(univ.image g).card≤(fb (-((c.1+1:ℕ):ℤ))).card:=
   card_le_card fun x hx=>by
    rcases mem_image.mp hx with ⟨⟨k,_ | _⟩,_,rfl⟩
    · exact LK.2 ⟨mem_univ _,(hk k).2.2.1⟩
    · exact LK.2 ⟨mem_univ _,(hk k).2.2.2.1⟩
  rwa [card_image_of_injective _ hgi,card_univ,Fintype.card_prod,Fintype.card_fin,
   Fintype.card_bool] at hle
 let ix:Fin 216 ⊕ Fin 27→ℤ:=
  Sum.elim (fun t=>((t.1+1:ℕ):ℤ)) (fun c=> -((c.1+1:ℕ):ℤ))
 have htot:(∑ x:Fin 216 ⊕ Fin 27,(fb (ix x)).card)≤U.card:= by
  rw[← card_biUnion fun x _ y _ hxy=>Finset.disjoint_left.mpr fun q h1 h2=>hxy (by
   have e:=(LK.1 h1).2.symm.trans (LK.1 h2).2
   rcases x with t₁ | c₁<;>rcases y with t₂ | c₂<;>simp[ix,Fin.ext_iff] at e ⊢<;>omega)]
  refine card_le_card (biUnion_subset.mpr fun x _ q hq=>
   LK.2 ⟨mem_univ _,fun he=> ?_⟩)
  have h0:=(LK.1 hq).2;rw[he] at h0;simp only[CN,Nat.beq_refl,
   ↓reduceIte] at h0;rcases x with t | c<;>simp[ix] at h0<;>omega
 have hU:U.card=702:= by
  have hp:U=univ \ univ.image (fun i:Fin 27=>(i,i)):= by
   ext ⟨a,b⟩;simp[U,eq_comm]
  rw[hp,card_sdiff_of_subset (Finset.subset_univ _),
   card_image_of_injective _ fun _ _ h=>(Prod.mk.inj h).1];simp
 rw[hU,Fintype.sum_sum_type] at htot
 have h1:(∑ _ :Fin 216,2)=432:= by simp
 have h2:(∑ _ :Fin 27,10)=270:= by simp
 rcases (by omega:∀ x y,432≤x→270≤y→x+y≤702→x=432∧y=270) _ _
  (h1 ▸ sum_le_sum fun t (_ :t∈univ)=>hge2 t)
  (h2 ▸ sum_le_sum fun c (_ :c∈univ)=>hge10 c) htot with ⟨e1,e2⟩
 have he1:=(sum_eq_sum_iff_of_le fun t (_ :t∈univ)=>hge2 t).mp (h1.trans e1.symm)
 have he2:=(sum_eq_sum_iff_of_le fun c (_ :c∈univ)=>hge10 c).mp (h2.trans e2.symm)
 exact⟨fun t ht=>(he1 ⟨t,ht⟩ (mem_univ _)).symm,fun c hc=>(he2 ⟨c,hc⟩ (mem_univ _)).symm⟩
private theorem EO {r : ℕ} (hr : 1 ≤ r) :
   let m := 2 * r
   (4 : ℚ) • (∑ s ∈ range (r + 1),((m.choose (2 * s) : ℚ) * (3 : ℚ) ^ (m - 2 * s)) • (A ^ (m - 2
    * s) * DL (2 * s))) +(∑ b ∈ range (m + 1), (m.choose b : ℚ) • (F b *∑ c ∈ range (m - b +
    1), ((m - b).choose c : ℚ) • (A ^ (m - b - c) * F c))) - ∑ j ∈ range (m + 1),
       ((m.choose j : ℚ) * ((2 : ℚ) ^ j + 10 * (-1 : ℚ) ^ j)) • (A ^ (m - j) * F j) = 0:=by
 classical
 intro m
 have hsum:∑ a:Fin 288,(C2 (T (C4 a.1)))^m=0:=
   ES BZ 288 C4 r hr ED EF
 have hsp:(∑ a:Fin 288,(C2 (T (C4 a.1)))^m) =(∑ t:Fin 36,(((3:ℚ)•A+(1:ℚ)•C2
  (T (B5 t.1)))^m +((3:ℚ)•A+(-1:ℚ)•C2 (T (B5 t.1)))^m)) +
     ∑ t:Fin 216,(C2 (T (C4 (72+t.1))))^m:= by
   rw[show (288:ℕ)=72+216 from rfl,sum_univ_add];refine LU (· + ·) ?_ rfl
   rw[show (72:ℕ)=36+36 from rfl,sum_univ_add,M7]
   refine LU (· + ·) (V rfl fun t _=>LS (·^m)
     (Dz _ 3 (B5 t.1) 1 fun s=>by simp[C4,Nat.ble_eq.mpr t.2]))
     (V rfl fun t _=>LS (·^m)
       (Dz _ 3 (B5 t.1) (-1) fun s=>by
         simp[C4,MS]))
 have h72:(2:ℚ)•(∑ t:Fin 36,(((3:ℚ)•A+(1:ℚ)•C2 (T (B5 t.1)))^m +
  ((3:ℚ)•A+(-1:ℚ)•C2 (T (B5 t.1)))^m)) =(4:ℚ)•∑ s∈range (r+1),
       ((m.choose (2*s):ℚ)*(3:ℚ)^(m-2*s))•(A^(m-2*s)*DL (2*s)):= by
   have hpm:∀ x:D,((3:ℚ)•A+(1:ℚ)•x)^m +((3:ℚ)•A+(-1:ℚ)•x)^m=(2:ℚ)•∑ s∈range (r+1),
    ((m.choose (2*s):ℚ)*(3:ℚ)^(m-2*s))•(A^(m-2*s)*x^(2*s)):=
     fun x=>by
       rw[show (-1:ℚ)•x= -x by rw[Algebra.smul_def,map_neg,map_one,neg_mul,ML],
         one_smul,
         add_comm _ x,add_comm _ (-x),
         add_pow,add_pow,
         ← sum_add_distrib,V rfl fun k _=>show x^k*((3:ℚ)•A)^(m-k)*(m.choose k:D) +
          (-x)^k*((3:ℚ)•A)^(m-k)*(m.choose k:D) =
           if k%2=0 then (2:ℚ)•(((m.choose k:ℚ)*(3:ℚ)^(m-k)) •
             (A^(m-k)*x^k)) else 0 by
           have hp:(-1:D)^k=if k%2=0 then 1 else -1:= by
             rw[← LR k 2];rcases LP k with h | h<;>
               simp[h,MU,pow_mul]
           rcases LP k with h | h<;>
             (rw[neg_pow];simp only[hp,h,↓reduceIte,show ¬(1=0) by omega,
               Algebra.smul_def,map_ofNat,map_mul,map_pow,map_natCast];ring1)]
       have hf:∀ (n:ℕ) (g:ℕ→ D),(∑ k∈range (2*n+1),
           if k%2=0 then g k else 0)=∑ s∈range (n+1),g (2*s):=fun n g=>by
         induction n with
         | zero => simp
         | succ n ih =>
           rw[show 2*(n+1)+1=2*n+1+1+1 by omega,M6,
             M6,ih,LO (by omega),MQ,LM (by omega),
             sum_range_succ (n:=n+1),MN,MK]
       rw[← hf r fun k=>((m.choose k:ℚ)*(3:ℚ)^(m-k))•(A^(m-k)*x^k),M8]
       exact V rfl fun k _=>by split_ifs<;>simp
   simp_rw[hpm,← M8];rw[MC,show (2:ℚ)*2=4 by norm_num,
     Finset.sum_comm]
   exact LS ((4:ℚ)• ·) (V rfl fun s _=>by
     rw[← M8];exact LS (_• ·) (EI _ _ _).symm)
 rcases ET with ⟨hc2,hc10⟩
 have hp_eq:∀ i<27,∀ j<27,i≠j →
     let cd:=CN i j
     cd≠0∧(if LV cd (cd.natAbs:ℤ) then cd.natAbs≤216∧∀ s<7,
         (if beq s 6 then 1 else 0)+BV i s+BV j s =
           C4 (72+cd.natAbs-1) s
       else cd.natAbs≤27∧∀ s<7,
         (if beq s 6 then 1 else 0)+BV i s+BV j s =
           (if beq s 6 then 1 else 0)-BV (cd.natAbs-1) s):=fun i hi j hj hne=>by
   have hlv:∀ a<27,∀ s<7,(BU.z a).z s=BV a s:=fun a ha s hs=>by
     unfold BU;rw[AB 5 _ 0 1 a (by omega),AB 3 _ 0 1 s (by omega)];simp
   have h:=A4 (A4 EU i hi) j hj
   simp only[CN,I1 hne,false_eq_true,↓reduceIte] at h ⊢
   rcases LG.1 h with ⟨h1,h2⟩
   have hnz:CO.z (27*i+j)≠0:=fun z=>by simp[z,LV] at h1
   refine⟨hnz,?_⟩;split_ifs at h2 ⊢
   · rcases LG.1 h2 with ⟨hb,hs7⟩;have hle:=LF.1 hb
     refine⟨hle,fun s hs=> ?_⟩;have h0:=(LW _ _).mp (A4 hs7 s hs)
     rwa [hlv i hi s hs,hlv j hj s hs,Dd _ (by omega) s hs] at h0
   · rcases LG.1 h2 with ⟨hb,hs7⟩;have hle:=LF.1 hb
     refine⟨hle,fun s hs=> ?_⟩;have h0:=(LW _ _).mp (A4 hs7 s hs)
     rwa [hlv i hi s hs,hlv j hj s hs,hlv _ (by omega) s hs] at h0
 have hpd:∀ i:ℕ,CN i i=0:=fun i=>by simp[CN]
 generalize CN=pc at hp_eq hc2 hc10 hpd
 have hfib:∀ {n:ℕ} (k:ℚ) (w:Fin n→ℤ) (g:Fin n→ D),
     (∀ x:Fin n,((univ.filter fun q:Fin 27×Fin 27=>
       pc q.1.1 q.2.1=w x).card:ℚ)=k) →
     (∑ i:Fin 27,∑ j:Fin 27,∑ x:Fin n,if pc i.1 j.1=w x then g x else 0) =
       k•∑ x:Fin n,g x:=fun k w g hcard=>by
   conv_lhs=>arg 2;ext i;rw[Finset.sum_comm]
   rw[Finset.sum_comm,M8];refine V rfl fun x _=> ?_
   rw[← Fintype.sum_prod_type',sum_ite,Finset.sum_const_zero,MQ,Finset.sum_const,←
    Nat.cast_smul_eq_nsmul ℚ,← hcard x]
 have h729:(∑ i:Fin 27,∑ j:Fin 27,(A+BT i+BT j)^m) =(∑ i:Fin 27,((1:ℚ)•A+(2:ℚ)•BT i)^m) +
  (10:ℚ)•(∑ c:Fin 27,((1:ℚ)•A+(-1:ℚ)•BT c)^m) +
     (2:ℚ)•∑ t:Fin 216,(C2 (T (C4 (72+t.1))))^m:= by
   have hcell:∀ i j:Fin 27,(A+BT i+BT j)^m =
       (if i=j then ((1:ℚ)•A+(2:ℚ)•BT i)^m else 0) +
       (∑ c:Fin 27,if pc i.1 j.1= -((c.1+1:ℕ):ℤ) then
         ((1:ℚ)•A+(-1:ℚ)•BT c)^m else 0) +
       ∑ t:Fin 216,if pc i.1 j.1=((t.1+1:ℕ):ℤ) then
         (C2 (T (C4 (72+t.1))))^m else 0:=fun i j=>by
     by_cases hij:i=j
     · subst hij;simp only[↓reduceIte,hpd i.1,show ∀ c:Fin 27,(0:ℤ)≠ -((c.1+1:ℕ):ℤ)
         by intro c;omega,show ∀ t:Fin 216,(0:ℤ)≠((t.1+1:ℕ):ℤ) by intro t;omega,
         Finset.sum_const_zero,MQ,MF,two_smul,MO]
     · rcases hp_eq i.1 i.2 j.1 j.2 (fun e=>hij (LB e)) with ⟨hnz,hbr⟩
       set cd:=pc i.1 j.1;rw[LO hij,MR]
       have hsum3:∀ (v:ℕ→ℤ),(∀ s<7,
           (if beq s 6 then 1 else 0)+BV i.1 s+BV j.1 s=v s) →
           A+BT i+BT j=C2 (T v):=fun v hv=>by
         unfold A BT;rw[← MB,← MB,C1,← Ay,← Ay]
         refine LS C2 (Az fun s=> ?_)
         simp only[y,← hv s.1 s.2]
       by_cases hp:LV cd (cd.natAbs:ℤ)=true
       · rw[LM hp] at hbr;have hce:=(LW _ _).mp hp
         let t0:Fin 216:=⟨cd.natAbs-1,by omega⟩
         simp only[show ∀ c:Fin 27,cd≠ -((c.1+1:ℕ):ℤ) by intro c;omega,↓reduceIte,
           Finset.sum_const_zero,zero_add,show ∀ t:Fin 216,cd=((t.1+1:ℕ):ℤ)↔t=t0
           from fun t=>⟨fun h=>LB (by dsimp[t0];omega),fun h=>by
             subst h;dsimp[t0];omega⟩,Finset.sum_ite_eq',mem_univ]
         rw[show 72+t0.1=72+cd.natAbs-1 by dsimp[t0];omega]
         exact LS (·^m) (hsum3 _ hbr.2)
       · rw[LO hp] at hbr
         have hce:cd= -(cd.natAbs:ℤ):=
           (Int.natAbs_eq cd).resolve_left fun h=>hp ((LW _ _).mpr h)
         let c0:Fin 27:=⟨cd.natAbs-1,by omega⟩
         simp only[show ∀ t:Fin 216,cd≠((t.1+1:ℕ):ℤ) by intro t;omega,↓reduceIte,
           Finset.sum_const_zero,add_zero,show ∀ c:Fin 27,cd= -((c.1+1:ℕ):ℤ)↔c=c0
           from fun c=>⟨fun h=>LB (by dsimp[c0];omega),fun h=>by
             subst h;dsimp[c0];omega⟩,Finset.sum_ite_eq',mem_univ]
         refine LS (·^m) ((hsum3 _ hbr.2).trans
           (Dz _ 1 (BV c0.1) (-1) fun s=>by simp[c0,MS]))
   simp_rw[hcell,M7]
   exact LU (· + ·) (LU (· + ·) (V rfl fun i _=>by simp)
     (hfib 10 _ _ fun c=>by exact_mod_cast hc10 c.1 c.2))
     (hfib 2 _ _ fun t=>by exact_mod_cast hc2 t.1 t.2)
 have htri:(∑ i:Fin 27,∑ j:Fin 27,(A+BT i+BT j)^m) =∑ b∈range (m+1),(m.choose b:ℚ)•(F b *
       ∑ c∈range (m-b+1),((m-b).choose c:ℚ)•(A^(m-b-c)*F c)):= by
   have h1:∀ i j:Fin 27,(A+BT i+BT j)^m=∑ b∈range (m+1),(m.choose b:ℚ)•((BT i)^b*∑ c∈range
    (m-b+1),
         ((m-b).choose c:ℚ)•(A^(m-b-c)*(BT j)^c)):=fun i j=>by
     rw[show A+BT i+BT j=BT i+(BT j+A) by ring1,add_pow]
     refine V rfl fun b _=> ?_
     rw[add_pow,EI,El,Algebra.smul_def,map_natCast,EI,EI]
     exact V rfl fun c _=>by rw[Algebra.smul_def,map_natCast];ring1
   simp_rw[h1];conv_lhs=>arg 2;ext i;rw[Finset.sum_comm]
   rw[Finset.sum_comm];refine V rfl fun b _=> ?_
   simp_rw[← M8,← EI];refine LS (_• ·) ?_
   rw[← El,Finset.sum_comm];refine LS (F b* ·) (V rfl fun c _=>
     by rw[← M8,← EI];rfl)
 have hlin :(∑ i:Fin 27,((1:ℚ)•A+(2:ℚ)•BT i)^m) +(10:ℚ)•(∑ c:Fin 27,((1:ℚ)•A+(-1:ℚ)•BT c)^m)
  =∑ j∈range (m+1),
       ((m.choose j:ℚ)*((2:ℚ)^j+10*(-1:ℚ)^j))•(A^(m-j)*F j):= by
   rw[EZ,EZ,M8,← M7]
   exact V rfl fun j _=>by
     rw[one_pow,MK,MC,← add_smul];congr 1;ring1
 have h2:=LS ((2:ℚ)• ·) hsum
 rw[MG,hsp,MH,h72] at h2;rw[htri,hlin] at h729
 rw[eq_sub_of_add_eq' h729.symm] at h2;linear_combination h2
private theorem Ec (n : ℤ) (x : D) : (n : ℚ) • x = (n : D) * x:=by
 rw[Algebra.smul_def,map_intCast]
private theorem Ek (x y : D) : x - y = x + (-1 : ℚ) • y:=by
 simp only[Algebra.smul_def,map_neg,map_one,neg_one_mul,MS]
private theorem EM (n : ℕ) (x : D) : (n : ℚ) • x = (n : D) * x:=by
 rw[Algebra.smul_def,map_natCast]
private theorem Dx {n : ℤ} (hn : n ≠ 0) {x : D} (h : (n : D) * x = 0) : x =
 0:=by
 have h1:(n:ℚ)•x=0:= by rwa [Ec]
 exact(smul_eq_zero.mp h1).resolve_left (Int.cast_ne_zero.mpr hn)
private theorem ER (r : ℕ) (hr : 1 ≤ r) : ((3 : D) ^ (2 * r)) * A ^ (2 * r) + ∑ k
 ∈ range (2 * r + 1), (((2 * r).choose k : D) * (-1 : D) ^ k) * (A ^ (2 * r - k) * F
 k) = 0:=by
 have h:=EQ hr
 simp only[Algebra.smul_def,map_pow,map_mul,map_natCast,map_neg,map_one,map_ofNat] at h;exact h
private theorem CI (d : ℕ) : ((3 : D) ^ d) * CA d = ∑ k ∈ range (d + 1), ((d.choose k :
 D) * (2 : D) ^ (d - k)) * (A ^ (d - k) * F k):=by
 have h:=CG d;simp only[Algebra.smul_def,map_pow,map_mul,map_natCast,map_ofNat] at h;exact h
private theorem Cf : F 2 = (-36 : D) * A ^ 2:=by
 have h:=ER 1 (by omega)
 simp only[M6,range_zero,sum_empty,CV,CW] at h
 norm_num[Nat.choose] at h;linear_combination h
private theorem BK (i : ℕ) (hs : (BL i : ℚ) ≠ 0) : (BL i : D) * BC
 i = F (m i):=by unfold BC;rw[← Ec,MC,mul_inv_cancel₀ hs,MF]
private theorem BD : BC 0 = (3 : D) * A ^ 2 :=
 LJ (Dx (n := -12) (by norm_num) (by
  have h := BK 0 (by norm_num [BL]); dsimp [BL, m] at h
  push_cast at h ⊢; rw [mul_sub, h, Cf]; ring1))
private theorem Ch : F 4 = (108 : D) * A ^ 4:=by
 have h:=D8;simp only[AR,j,BD,MF] at h;rw[h];ring1
private theorem Ci : F 5 = (936 : D) * A ^ 5 + (5832 : D) * E:=by
 have h:=CI 5
 have hp5:CA 5=(24:D)*E:= by
  unfold E;change _=((24:ℤ):D)*_;rw[← Ec,MC];norm_num
 rw[hp5] at h
 simp only[M6,range_zero,sum_empty,CV,CW,Cf,Cg,Ch] at h
 norm_num[Nat.choose] at h;linear_combination -h
private theorem BE : (5 : D) * BC 1 = (78 : D) * A ^ 5 + (486 : D) *
 E:=by
 refine LJ (Dx (n:=12) (by norm_num) ?_)
 have h:(60:D)*BC 1=F 5:= by
  unfold BC BL m
  simp only[Algebra.smul_def];rw[← map_ofNat (algebraMap ℚ D),← MI,← map_mul];norm_num
 norm_num only[Int.cast_ofNat];rw[mul_sub,show (12:D)*(5*BC 1)=60*BC 1
  by ring1,h,Ci];ring1
private theorem Cj : F 6 = (3780 : D) * A ^ 6 + (34992 : D) * (A * E):=by
 have h:=ER 3 (by omega)
 simp only[M6,range_zero,sum_empty,CV,CW,Cf,Cg,Ch,Ci] at h
 norm_num[Nat.choose] at h;linear_combination h
private theorem BF : BC 2 = (630 : D) * A ^ 6 + (5832 : D) * (A * E) :=
 LJ (Dx (n := 6) (by norm_num) (by
  have h := BK 2 (by norm_num [BL]); dsimp [BL, m] at h
  push_cast at h ⊢; rw [mul_sub, h, Cj]; ring1))
private theorem Ck : F 7 = (-9828 : D) * A ^ 7 + (-61236 : D) * (A ^ 2 *
 E):=by
 have h:=D9;simp only[AS,j,BD,MF] at h
 refine LJ (Dx (n:=5) (by norm_num) ?_)
 push_cast at h ⊢;rw[mul_sub,h];linear_combination (-630:D)*A^2*BE
private theorem Cl : F 8 = (-145188 : D) * A ^ 8 + (-1143072 : D) * (A ^ 3 *
 E):=by
 have h:=ER 4 (by omega)
 simp only[M6,range_zero,sum_empty,CV,CW,Cf,Cg,Ch,Ci,Cj,Ck] at h
 norm_num[Nat.choose] at h;linear_combination h
private theorem BG : BC 3 = (-36297 : D) * A ^ 8 + (-285768 : D) * (A ^ 3 *
 E) :=
 LJ (Dx (n := 4) (by norm_num) (by
  have h := BK 3 (by norm_num [BL]); dsimp [BL, m] at h
  push_cast at h ⊢; rw [mul_sub, h, Cl]; ring1))
private theorem Cm : F 9 = (-681912 : D) * A ^ 9 + (-5878656 : D) * (A ^ 4 *
 E) + (9920232 : D) * S:=by
 have h:=CI 9
 have hp9:CA 9=(504:D)*S:= by
  unfold S;change _=((504:ℤ):D)*_;rw[← Ec,MC];norm_num
 rw[hp9] at h
 simp only[M6,range_zero,sum_empty,CV,CW,Cf,Cg,Ch,Ci,Cj,Ck,Cl] at h
 norm_num[Nat.choose] at h;linear_combination -h
private theorem BH : BC 4 = (-2706 : D) * A ^ 9 + (-23328 : D) * (A ^ 4 *
 E) + (39366 : D) * S :=
 LJ (Dx (n := 252) (by norm_num) (by
  have h := BK 4 (by norm_num [BL]); dsimp [BL, m] at h
  push_cast at h ⊢; rw [mul_sub, h, Cm]; ring1))
private theorem Ee : (3 : D) * E ^ 2 = (-2 : D) * A ^ 10 - (18 : D) *
 (A ^ 5 * E) + (50 : D) * (A * S):=by
 have h10:=LS ((25:D)* ·) Cz
 simp only[AI,j,MF,BD,BF,BG] at h10
 have h1s:(25:D)*(BC 1*BC 1) =
  ((78:D)*A^5+486*E)^2:= by
  have :=BE;linear_combination (5*BC 1+78*A^5+486*E)*this
 have h10':(25:D)*F 10 =(46625220:D)*A^10+(378438480:D)*(A^5*E) +
   (148803480:D)*E^2:= by
  norm_num only[Int.cast_ofNat,Int.cast_neg] at h10
  linear_combination h10+(630:D)*h1s
 have ho:=LS ((25:D)* ·) (ER 5 (by omega))
 simp only[M6,range_zero,sum_empty,CV,CW,Cf,Cg,Ch,Ci,Cj,Ck,Cl,Cm]
  at ho
 norm_num[Nat.choose] at ho
 refine LJ (Dx (n:=49601160) (by norm_num) ?_)
 norm_num only[Int.cast_ofNat];linear_combination ho-h10'
private theorem CX : F 10 = (-2103084 : D) * A ^ 10 + (-20575296 : D) * (A ^ 5
 * E) + (99202320 : D) * (A * S):=by
 have ho:=ER 5 (by omega)
 simp only[M6,range_zero,sum_empty,CV,CW,Cf,Cg,Ch,Ci,Cj,Ck,Cl,Cm]
  at ho
 norm_num[Nat.choose] at ho;linear_combination ho
private theorem CY : F 11 = (-29971656 : D) * A ^ 11 + (-268379892 : D) * (A ^
 6 * E) + (896363820 : D) * (A ^ 2 * S):=by
 have h:=LS ((5:D)* ·) D0
 simp only[AJ,j,MF,BD,BF,BH] at h
 refine LJ (Dx (n:=5) (by norm_num) ?_)
 norm_num only[Int.cast_ofNat,Int.cast_neg] at h ⊢;linear_combination h+((44550:D) *
  A^6+110*((630:D)*A^6+5832*(A*E)))*BE+(103926240 :
  D)*A*Ee
private theorem CZ : F 12 = (-310126644 : D) * A ^ 12 + (-2666285424 : D) * (A
 ^ 7 * E) + (6391463760 : D) * (A ^ 3 * S):=by
 have h:=ER 6 (by omega)
 simp only[M6,range_zero,sum_empty,CV,CW,Cf,Cg,Ch,Ci,Cj,Ck,Cl,Cm,
  CX,CY] at h
 norm_num[Nat.choose] at h;linear_combination h
private theorem BI : BC 5 = (-51687774 : D) * A ^ 12 + (-444380904 : D) *
 (A ^ 7 * E) + (1065243960 : D) * (A ^ 3 * S):=by
 refine LJ (Dx (n:=6) (by norm_num) ?_)
 have h:(6:D)*BC 5=F 12:= by
  unfold BC BL m
  simp only[Algebra.smul_def];rw[← map_ofNat (algebraMap ℚ D),← MI,← map_mul];norm_num
 push_cast;rw[mul_sub,h,CZ];ring1
private def BB : ℕ → ℚ × ℚ × ℚ
 | 0 => (3, 0, 0)
 | 1 => (78/5,486/5,0)
 | 2 => (630,5832,0)
 | 3 => (-36297,-285768,0)
 | 4 => (-2706,-23328,39366)
 | 5 => (-51687774,-444380904,1065243960)
 | _ => (0,0,0)
private theorem BJ (i : ℕ) (hi : i < 6) :
 let (a, b, c) := BB i
 BC i = a • A ^ (m i) +
  (if 5 ≤ m i then b • (A ^ (m i - 5) * E) else 0) +
  (if 9 ≤ m i then c • (A ^ (m i - 9) * S) else 0):=by
 rcases (show i=0∨i=1∨i=2∨i=3∨i=4∨i=5 by omega) with
  rfl | rfl | rfl | rfl | rfl | rfl
 · simp[BB,m,BD,Algebra.smul_def,map_ofNat]
 · simp only[BB,m,show (5:ℕ)≤5 from le_rfl,show ¬(9≤5) by omega,
    ↓reduceIte,Nat.sub_self,MV,ML,MQ]
   refine LJ (Dx (n:=5) (by norm_num) ?_)
   rw[← Ec 5,smul_sub,MH,MC,MC,Ec 5 (BC 1)]
   norm_num;rw[BE];simp only[Algebra.smul_def,map_ofNat];ring1
 · simp[BB,m,BF,Algebra.smul_def,map_ofNat]
 · simp[BB,m,BG,Algebra.smul_def,map_ofNat]
 · simp[BB,m,BH,Algebra.smul_def,map_ofNat]
 · simp[BB,m,BI,Algebra.smul_def,map_ofNat]
private theorem Er : E ^ 2 = (-2 / 3 : ℚ) • A ^ 10 + (-6 : ℚ) • (A ^ 5 * E) + (50
 / 3 : ℚ) • (A * S):=by
 refine LJ (Dx (n:=3) (by norm_num) ?_)
 rw[← Ec 3,smul_sub,MH,MH,MC,MC,MC,Ec 3 (E^2)]
 norm_num;rw[Ee];simp only[Algebra.smul_def,map_ofNat,map_neg];ring1
private theorem E9 {d₁ d₂ k₁ k₂ : ℕ} (q₁ q₂ : ℚ) (x₁ x₂ : D) (h₁ : q₁ = 0 ∨ k₁ ≤ d₁) (h₂
 : q₂ = 0 ∨ k₂ ≤ d₂) : (q₁ • (A ^ (d₁ - k₁) * x₁)) * (q₂ • (A ^ (d₂ - k₂) * x₂)) = (q₁ * q₂) •
 (A ^ (d₁ + d₂ - (k₁ + k₂)) * (x₁ * x₂)):=by
 rcases h₁ with rfl | _;· simp
 rcases h₂ with rfl | _;· simp
 rw[smul_mul_smul_comm,show d₁+d₂-(k₁+k₂)=d₁-k₁+(d₂-k₂) by omega,MU]
 exact LS (_• ·) (by ring1)
private theorem Ea (d₁ d₂ : ℕ) (a₁ b₁ c₁ a₂ b₂ c₂ : ℚ) (hb₁ : b₁ = 0 ∨ 5 ≤ d₁) (hc₁ : c₁ =
 0 ∨ 9 ≤ d₁) (hb₂ : b₂ = 0 ∨ 5 ≤ d₂) (hc₂ : c₂ = 0 ∨ 9 ≤ d₂) : (a₁ • A ^ d₁ + b₁ • (A ^ (d₁ -
 5) * E) + c₁ • (A ^ (d₁ - 9) * S)) * (a₂ • A ^ d₂ + b₂ • (A ^ (d₂ - 5) * E) + c₂ •
 (A ^ (d₂ - 9) * S)) = (a₁ * a₂ + (-2 / 3) * b₁ * b₂) • A ^ (d₁ + d₂) + (a₁ * b₂ + b₁ * a₂ -
 6 * b₁ * b₂) • (A ^ (d₁ + d₂ - 5) * E) + (a₁ * c₂ + c₁ * a₂ + (50 / 3) * b₁ * b₂) • (A ^
 (d₁ + d₂ - 9) * S) + (b₁ * c₂ + c₁ * b₂) • (A ^ (d₁ + d₂ - 14) * (E * S)) + (c₁ * c₂) •
 (A ^ (d₁ + d₂ - 18) * S ^ 2):=by
 have o1:∀ d:ℕ,0≤d:=Nat.zero_le
 have hu:(b₁*b₂)•(A^(d₁+d₂-(5+5))*(E*E)) =
  ((-2/3)*b₁*b₂)•A^(d₁+d₂)+(-6*b₁*b₂)•(A^(d₁+d₂-5)*E) +
  ((50/3)*b₁*b₂)•(A^(d₁+d₂-9)*S):= by
  rcases hb₁ with rfl | _;· simp
  rcases hb₂ with rfl | _;· simp
  rw[← sq,Er];simp only[MN,ME,← MI,← MU,← pow_succ,
   MH,MC,show d₁+d₂-(5+5)+10=d₁+d₂ by omega,
   show d₁+d₂-(5+5)+5=d₁+d₂-5 by omega,
   show d₁+d₂-(5+5)+1=d₁+d₂-9 by omega];module
 have h1:=E9 (d₁:=d₁) (d₂:=d₂) (k₁:=0) (k₂:=5) a₁ b₂ 1 E (.inr (o1 _)) hb₂
 have h2:=E9 (d₁:=d₁) (d₂:=d₂) (k₁:=0) (k₂:=9) a₁ c₂ 1 S (.inr (o1 _)) hc₂
 have h3:=E9 (d₁:=d₁) (d₂:=d₂) (k₁:=5) (k₂:=0) b₁ a₂ E 1 hb₁ (.inr (o1 _))
 have h4:=E9 (d₁:=d₁) (d₂:=d₂) (k₁:=9) (k₂:=0) c₁ a₂ S 1 hc₁ (.inr (o1 _))
 simp only[Nat.sub_zero,Nat.zero_add,Nat.add_zero,MK,ML] at h1 h2 h3 h4
 simp only[add_mul,MN,h1,h2,h3,h4,smul_mul_smul_comm a₁ _ a₂,← MU,E9 b₁ b₂ E E hb₁
  hb₂,E9 b₁ c₂ E S hb₁ hc₂,E9 c₁ b₂ S E hc₁ hb₂,E9 c₁ c₂ S S
  hc₁ hc₂,hu,mul_comm S E]
 rw[← sq];norm_num only[reduceAdd];module
private def Hm (f : Bool) : ℕ → A0 → ℚ × ℚ × ℚ × ℚ
 | _, .l c => (c, 0, 0, 0)
 | d,.b x y =>
     let (a1,b1,c1,u1):=Hm f d x;let (a2,b2,c2,u2):=Hm f d y
     (a1+a2,b1+b2,c1+c2,u1+u2)
 | d,.z i x =>
     let di:=m i;let dx:=d-di
     let (ax,bx,cx,_):=Hm f dx x;let (ga,gb,gc):=BB i
     let b':=if 5≤dx then bx else 0;let c':=if 9≤dx then cx else 0
     let gb':=if 5≤di then gb else 0;let gc':=if 9≤di then gc else 0
     let bc:=if f then gb'*c'+gc'*b' else 0
     (ga*ax+(-2/3)*gb'*b'+(3/2)*bc,
      ga*b'+gb'*ax-6*gb'*b'+13*bc,
      ga*c'+gc'*ax+(50/3)*gb'*b'-33*bc,
      if f then gc'*c' else gb'*c'+gc'*b')
private theorem Hn (f : Bool) (lim : ℕ) (z : D) (hlim : if f then lim = 18 ∧ z =
 S ^ 2 ∧ E * S = (3 / 2 : ℚ) • A ^ 14 + (13 : ℚ) • (A ^ 9 * E) + (-33 : ℚ) • (A ^
 5 * S) else lim = 14 ∧ z = E * S) : ∀ (d : ℕ) (e : A0), d ≤ lim → Hr d e = true →
 j BC e = (Hm f d e).1 • A ^ d + (if 5 ≤ d then (Hm f d e).2.1 else 0) • (A
 ^ (d - 5) * E) + (if 9 ≤ d then (Hm f d e).2.2.1 else 0) • (A ^ (d - 9) * S) + (if
 lim ≤ d then (Hm f d e).2.2.2 else 0) • z
 | d, .l c, _, hh => by
   rcases (by simpa[Hr,Bool.or_eq_true,LW,Nat.beq_eq] using hh:c=0∨d=0)
     with rfl | rfl<;>(cases f<;>simp_all [j,Hm,Ec])
 | d,.b x y,hd,hh => by
   rcases LG.1 hh with ⟨hx,hy⟩
   have ix:=Hn f lim z hlim d x hd hx;have iy:=Hn f lim z hlim d y hd hy
   unfold Hm;rcases qx:Hm f d x with ⟨a1,b1,c1,u1⟩
   rcases qy:Hm f d y with ⟨a2,b2,c2,u2⟩;rw[qx] at ix;rw[qy] at iy
   dsimp only at ix iy ⊢;rw[j,ix,iy];split_ifs<;>module
 | d,.z i x,hd,hh => by
   simp only[Hr,LG,LF] at hh;rcases hh with ⟨⟨hi6,hid⟩,hx⟩;set di:=m i;set dx:=d-di
   have hdi:2≤di:= by
     rcases (show i=0∨i=1∨i=2∨i=3∨i=4∨i=5 by omega) with
       rfl | rfl | rfl | rfl | rfl | rfl<;>simp[di,m]
   have ix:=Hn f lim z hlim dx x (by omega) hx
   have hg:=BJ i hi6;rw[Hm];dsimp only
   rcases qg:BB i with ⟨ga,gb,gc⟩;rcases qx:Hm f dx x with ⟨ax,bx,cx,ux⟩
   simp only[show m i=di from rfl,qg,qx] at hg ix ⊢
   rw[LO (show ¬(lim≤dx) by cases f<;>simp_all<;>omega),zero_smul,MQ] at ix
   have hif :∀ (p:Prop) [Decidable p] (q:ℚ) (w:D),
       (if p then q•w else 0)=(if p then q else 0)•w:=fun _ _ _ _=>by split_ifs<;>simp
   rw[hif,hif] at hg
   have hm:=Ea di dx ga (if 5≤di then gb else 0) (if 9≤di then gc else 0)
     ax (if 5≤dx then bx else 0) (if 9≤dx then cx else 0)
     (by split_ifs with h<;>simp[h]) (by split_ifs with h<;>simp[h])
     (by split_ifs with h<;>simp[h]) (by split_ifs with h<;>simp[h])
   rw[j,hg,ix,hm,show di+dx=d by omega]
   set gb':=if 5≤di then gb else 0;set gc':=if 9≤di then gc else 0
   set b':=if 5≤dx then bx else 0;set c':=if 9≤dx then cx else 0
   have h05:¬(5≤d)→ gb'=0∧b'=0:=fun h=>⟨LO (by omega),LO (by omega)⟩
   have h09:¬(9≤d)→ gc'=0∧c'=0∧gb'*b'=0:=fun h=>
     ⟨LO (by omega),LO (by omega),by
       by_cases h1:5≤di;(· simp[b',show ¬(5≤dx) by omega]);(· simp[gb',h1])⟩
   have h14:¬(14≤d)→ gb'*c'+gc'*b'=0:=fun h=>by
     have p1:gb'*c'=0:= by
       by_cases h1:5≤di;(· simp[c',show ¬(9≤dx) by omega]);(· simp[gb',h1])
     have p2:gc'*b'=0:= by
       by_cases h1:9≤di;(· simp[b',show ¬(5≤dx) by omega]);(· simp[gc',h1])
     rw[p1,p2,MQ]
   have h18:¬(18≤d)→ gc'*c'=0:=fun h=>by
     by_cases h1:9≤di;(· simp[c',show ¬(9≤dx) by omega]);(· simp[gc',h1])
   cases f
   · rcases hlim with ⟨rfl,rfl⟩;rw[h18 (by omega),zero_smul,MQ]
     by_cases d14:14≤d
     · simp only[false_eq_true,↓reduceIte,d14,show 5≤d by omega,show 9≤d by omega,
         show d-14=0 by omega,MV,ML];module
     · simp only[false_eq_true,↓reduceIte,d14,h14 d14,zero_smul,MQ]
       split_ifs with d5 d9 d9
       · module
       · rcases h09 d9 with ⟨e1,e2,e3⟩;simp only[e1,e2,mul_assoc (50/3:ℚ),e3];module
       · omega
       · rcases h05 d5 with ⟨f1,f2⟩;rcases h09 d9 with ⟨e1,e2,_⟩;simp[f1,f2,e1,e2]
   · rcases hlim with ⟨rfl,rfl,hr14⟩
     have huv:(gb'*c'+gc'*b')•(A^(d-14)*(E*S)) =((3/2)*(gb'*c'+gc'*b'))•A^d +
      (13*(gb'*c'+gc'*b'))•(A^(d-5)*E) +
         (-33*(gb'*c'+gc'*b'))•(A^(d-9)*S):= by
       by_cases d14:14≤d
       · rw[hr14];simp only[MN,ME,← MI,← MU,MH,MC,
           show d-14+14=d by omega,show d-14+9=d-5 by omega,
           show d-14+5=d-9 by omega];module
       · simp[h14 d14]
     rw[huv]
     by_cases d18:18≤d
     · simp only[↓reduceIte,d18,show 5≤d by omega,show 9≤d by omega,
         show d-18=0 by omega,MV,ML];module
     · simp only[↓reduceIte,d18,h18 d18,zero_smul,MQ]
       split_ifs with d5 d9 d9
       · module
       · rcases h09 d9 with ⟨e1,e2,e3⟩;simp only[e1,e2,mul_assoc (50/3:ℚ),e3];module
       · omega
       · rcases h05 d5 with ⟨f1,f2⟩;rcases h09 d9 with ⟨e1,e2,_⟩;simp[f1,f2,e1,e2]
private theorem Ca : F 13 = (8471080332 / 5 : ℚ) • A ^ 13 + (75065345784 / 5 : ℚ) • (A ^
 8 * E) + (-44888341212 : ℚ) • (A ^ 4 * S):=by
 have h:=LS ((5:ℚ)⁻¹• ·) D1
 rw[MC,show (5:ℚ)⁻¹*5=1 by norm_num,MF,
  Hn false 14 (E*S) ⟨rfl,rfl⟩ 13 AK (by omega) rfl] at h
 have hv:Hm false 13 AK =
  ((8471080332:ℚ),(75065345784:ℚ),(-224441706060:ℚ),(0:ℚ)):= by
  norm_num[AK,Hm,BB,m]
 rw[hv] at h;simp only[show (5:ℕ)≤13 by omega,show (9:ℕ)≤13 by omega,
  show ¬(14≤13) by omega,↓reduceIte,MH,MC] at h
 norm_num at h;exact h
private theorem Ef : E * S = (3 / 2 : ℚ) • A ^ 14 + (13 : ℚ) • (A ^ 9 * E) +
 (-33 : ℚ) • (A ^ 5 * S):=by
 have h14:=D2
 rw[Hn false 14 (E*S) ⟨rfl,rfl⟩ 14 AL (by omega) rfl] at h14
 have hv:Hm false 14 AL =
  ((743664740256:ℚ),(6521798234952:ℚ),(-17968555902528:ℚ),(768986623944:ℚ)):= by
  norm_num[AL,Hm,BB,m]
 rw[hv] at h14;norm_num at h14
 have ho:=LS ((45:ℚ)• ·) (EQ (r:=7) (by omega))
 simp only[MG,M6,range_zero,sum_empty,CV,CW,Cf,Cg,Ch,Ci,Cj,Ck,Cl,
  Cm,CX,CY,CZ,Ca] at ho
 rw[MH,MH] at ho
 simp only[choose_self,Nat.sub_self,MV,ML,Nat.cast_one,
  show (-1:ℚ)^14=1 by norm_num,MK,MF] at ho
 rw[h14] at ho
 simp only[← F8,show f 14 0=1 from rfl,show f 14 1=14 from rfl,show
  f 14 2=91 from rfl,show f 14 3=364 from rfl,show f 14 4=1001 from rfl,
  show f 14 5=2002 from rfl,show f 14 6=3003 from rfl,show f 14 7=3432 from
  rfl,show f 14 8=3003 from rfl,show f 14 9=2002 from rfl,show f 14 10=1001
  from rfl,show f 14 11=364 from rfl,show f 14 12=91 from rfl,show f 14
  13=14 from rfl] at ho
 have hlin :(768986623944:ℚ)•(E*S - ((3/2:ℚ)•A^14+(13:ℚ)•(A^9*E) +
   (-33:ℚ)•(A^5*S)))=0:= by
  refine(smul_right_injective D (show (15:ℚ)≠0 by norm_num)) ?_
  dsimp only;rw[MG]
  conv_lhs=>rw[← sub_zero ((15:ℚ)•_),← smul_zero (15:ℚ),← ho]
  rw[show (27:D)=(27:ℚ)•1 by rw[Algebra.smul_def,map_ofNat,MK]]
  simp only[MS,MN,MH,smul_neg,ME,MC,MM,MK,← MI,← MU,Nat.reduceMul,Nat.reduceSub,
   reduceAdd]
  norm_num;simp only[Algebra.smul_def,map_neg,map_ofNat];ring1
 exact sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_left (by norm_num))
private theorem Eb (d : ℕ) (hd9 : 9 ≤ d) (hd : d ≤ 17) (den : ℚ) (hden : den ≠ 0) (e :
 A0) (hh : Hr d e = true) (hrel : den • F d = j BC e) (a b c : ℚ) (hv : Hm
 true d e = (den * a, den * b, den * c, 0)) : F d = a • A ^ d + b • (A ^ (d - 5) * E) + c
 • (A ^ (d - 9) * S):=by
 have h:=LS (den⁻¹• ·) hrel
 rw[MC,inv_mul_cancel₀ hden,MF,
  Hn true 18 (S^2) ⟨rfl,rfl,Ef⟩ d e (by omega) hh,hv] at h
 simpa only[show 5≤d by omega,hd9,show ¬(18≤d) by omega,↓reduceIte,zero_smul,MQ,
  MH,MC,inv_mul_cancel_left₀ hden] using h
private theorem Cb : F 14 = (210793852908 / 5 : ℚ) • A ^ 14 + (1835402705136 / 5 : ℚ) •
 (A ^ 9 * E) + (-963224766504 : ℚ) • (A ^ 5 * S) :=
 Eb 14 (by omega) (by omega) 45 (by norm_num) AL rfl D2 _ _ _
  (by norm_num [AL, Hm, BB, m])
private theorem Cc : F 15 = (350578224360 : ℚ) • A ^ 15 + (3043845604800 : ℚ) • (A ^ 10 *
 E) + (-7802262468000 : ℚ) • (A ^ 6 * S) :=
 Eb 15 (by omega) (by omega) 2 (by norm_num) AM rfl D3 _ _ _
  (by norm_num [AM, Hm, BB, m])
private theorem Cd : F 16 = (1943201555676 : ℚ) • A ^ 16 + (16850810785536 : ℚ) • (A ^ 11
 * E) + (-42784770188160 : ℚ) • (A ^ 7 * S):=by
 have ho:=EQ (r:=8) (by omega)
 simp only[M6,range_zero,sum_empty,CV,CW,Cf,Cg,Ch,Ci,Cj,Ck,Cl,Cm,
  CX,CY,CZ,Ca,Cb,Cc,choose_self,Nat.sub_self,MV,ML,Nat.cast_one,
  show (-1:ℚ)^16=1 by norm_num,MK,MF] at ho
 simp only[← F8,show f 16 0=1 from rfl,show f 16 1=16 from rfl,show
  f 16 2=120 from rfl,show f 16 3=560 from rfl,show f 16 4=1820 from rfl,
  show f 16 5=4368 from rfl,show f 16 6=8008 from rfl,show f 16 7=11440
  from rfl,show f 16 8=12870 from rfl,show f 16 9=11440 from rfl,show f 16
  10=8008 from rfl,show f 16 11=4368 from rfl,show f 16 12=1820 from rfl,show
  f 16 13=560 from rfl,show f 16 14=120 from rfl,show f 16 15=16 from rfl]
  at ho
 refine LJ ((smul_right_injective D (show (15:ℚ)≠0 by norm_num)) ?_)
 dsimp only;rw[MG]
 conv_lhs=>rw[← sub_zero ((15:ℚ)•_),← smul_zero (15:ℚ),← ho]
 rw[show (27:D)=(27:ℚ)•1 by rw[Algebra.smul_def,map_ofNat,MK]]
 simp only[MS,MN,MH,smul_neg,ME,MC,MM,MK,← MI,← MU,Nat.reduceMul,Nat.reduceSub,
  reduceAdd]
 norm_num;simp only[Algebra.smul_def,map_neg,map_ofNat];ring1
private theorem Ce : F 17 = (94138699448736 / 5 : ℚ) • A ^ 17 + (817902578129112 / 5 : ℚ) •
 (A ^ 12 * E) + (-421681919148072 : ℚ) • (A ^ 8 * S) :=
 Eb 17 (by omega) (by omega) 45 (by norm_num) AN rfl D4 _ _ _
  (by norm_num [AN, Hm, BB, m])
private theorem Eg : S ^ 2 = (118 / 5 : ℚ) • A ^ 18 + (1026 / 5 : ℚ) • (A ^ 13 * E)
 + (-532 : ℚ) • (A ^ 9 * S):=by
 have h18:=D5
 rw[Hn true 18 (S^2) ⟨rfl,rfl,Ef⟩ 18 AO (by omega) rfl] at h18
 have hv:Hm true 18 AO=((-23240798953317720:ℚ),(-201535399424442240:ℚ),
  (511822123797031200:ℚ),(5142309634594800:ℚ)):= by
  norm_num[AO,Hm,BB,m]
 rw[hv] at h18;norm_num[← sq] at h18
 have ho:=LS ((450:ℚ)• ·) (EQ (r:=9) (by omega))
 simp only[MG,M6,range_zero,sum_empty,CV,CW,Cf,Cg,Ch,Ci,Cj,Ck,Cl,
  Cm,CX,CY,CZ,Ca,Cb,Cc,Cd,Ce] at ho
 rw[MH,MH] at ho
 simp only[choose_self,Nat.sub_self,MV,ML,Nat.cast_one,
  show (-1:ℚ)^18=1 by norm_num,MK,MF] at ho
 rw[h18] at ho
 simp only[← F8,show f 18 0=1 from rfl,show f 18 1=18 from rfl,show
  f 18 2=153 from rfl,show f 18 3=816 from rfl,show f 18 4=3060 from rfl,
  show f 18 5=8568 from rfl,show f 18 6=18564 from rfl,show f 18 7=31824
  from rfl,show f 18 8=43758 from rfl,show f 18 9=48620 from rfl,show f 18
  10=43758 from rfl,show f 18 11=31824 from rfl,show f 18 12=18564 from rfl,show
  f 18 13=8568 from rfl,show f 18 14=3060 from rfl,show f 18 15=816 from
  rfl,show f 18 16=153 from rfl,show f 18 17=18 from rfl] at ho
 have hlin :(5142309634594800:ℚ)•(S^2 - ((118/5:ℚ)•A^18+(1026/5:ℚ)•(A^13*E) +
   (-532:ℚ)•(A^9*S)))=0:= by
  refine(smul_right_injective D (show (15:ℚ)≠0 by norm_num)) ?_
  dsimp only;rw[MG]
  conv_lhs=>rw[← sub_zero ((15:ℚ)•_),← smul_zero (15:ℚ),← ho]
  rw[show (27:D)=(27:ℚ)•1 by rw[Algebra.smul_def,map_ofNat,MK]]
  simp only[MS,MN,MH,smul_neg,ME,MC,MM,MK,← MI,← MU,Nat.reduceMul,Nat.reduceSub,
   reduceAdd]
  norm_num;simp only[Algebra.smul_def,map_neg,map_ofNat];ring1
 exact sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_left (by norm_num))
private theorem En : (59 : ℚ) • A ^ 19 + (513 : ℚ) • (A ^ 14 * E) + (-1330 : ℚ) • (A
 ^ 10 * S) = 0:=by
 have hl:(E^2)*S =(-2/3:ℚ)•(A^10*S)+(-6:ℚ)•(A^5*(E*S)) +
  (50/3:ℚ)•(A*S^2):= by
  rw[Er];simp only[add_mul,smul_mul_assoc,MI,← sq]
 have hr:E*(E*S) =(3/2:ℚ)•(A^14*E)+(13:ℚ)•(A^9*E^2) +
  (-33:ℚ)•(A^5*(E*S)):= by
  conv_lhs=>arg 2;rw[Ef]
  simp only[MN,ME]
  rw[mul_comm E (A^14),mul_left_comm E (A^9) E,sq,mul_left_comm E (A^5) S]
 have h1:(0:D)=(E^2)*S-E*(E*S):= by ring1
 rw[hl,hr,Er,Ef,Eg] at h1
 simp only[Ek,MN,ME,MH,MC,← MI,← MU,← MT] at h1
 norm_num only[reduceAdd] at h1
 rw[show A^9*A=A^10 by ring1] at h1
 have h3:(15/2:ℚ)•((59:ℚ)•A^19+(513:ℚ)•(A^14*E) +
  (-1330:ℚ)•(A^10*S))=0:= by rw[h1];module
 exact(smul_eq_zero.mp h3).resolve_left (by norm_num)
private theorem Eo : (39 : ℚ) • A ^ 23 + (338 : ℚ) • (A ^ 18 * E) + (-855 : ℚ) • (A
 ^ 14 * S) = 0:=by
 have hl:(E*S)*S =(3/2:ℚ)•(A^14*S)+(13:ℚ)•(A^9*(E*S)) +
  (-33:ℚ)•(A^5*S^2):= by
  conv_lhs=>arg 1;rw[Ef]
  simp only[add_mul,smul_mul_assoc,MI,← sq]
 have hr:E*(S^2) =(118/5:ℚ)•(A^18*E)+(1026/5:ℚ)•(A^13*E^2) +
  (-532:ℚ)•(A^9*(E*S)):= by
  conv_lhs=>arg 2;rw[Eg]
  simp only[MN,ME]
  rw[mul_comm E (A^18),mul_left_comm E (A^13) E,sq,mul_left_comm E (A^9) S]
 have h1:(0:D)=(E*S)*S-E*(S^2):= by ring1
 rw[hl,hr,Er,Ef,Eg] at h1
 simp only[Ek,MN,ME,MH,MC,← MI,← MU] at h1;norm_num only[reduceAdd] at h1
 rw[show A^13*A=A^14 by ring1] at h1
 have h3:(9/2:ℚ)•((39:ℚ)•A^23+(338:ℚ)•(A^18*E) +
  (-855:ℚ)•(A^14*S))=0:= by rw[h1];module
 exact(smul_eq_zero.mp h3).resolve_left (by norm_num)
private theorem Ep : (3 : ℚ) • A ^ 23 + (23 : ℚ) • (A ^ 18 * E) = 0:=by
 have h1:A^4*((59:ℚ)•A^19+(513:ℚ)•(A^14*E) +
  (-1330:ℚ)•(A^10*S))=0:= by rw[En,MM]
 simp only[MN,ME,← MI,← MU] at h1;have h2:=Eo
 have hsc:(-475:ℚ)•((3:ℚ)•A^23+(23:ℚ)•(A^18*E))=0:= by
  have hz:(855:ℚ)•((59:ℚ)•A^23+(513:ℚ)•(A^18*E) +(-1330:ℚ)•(A^14*S)) -
   (1330:ℚ)•((39:ℚ)•A^23+(338:ℚ)•(A^18*E) +
    (-855:ℚ)•(A^14*S))=0:= by rw[h1,h2];simp
  rw[← hz,Ek];module
 exact(smul_eq_zero.mp hsc).resolve_left (by norm_num)
private def Ba (d : ℕ) (a b c : ℚ) : D:=
 a•A^d+b•(A^(d-5)*E)+c•(A^(d-9)*S)
private def Bi (d : ℕ) (t : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ:=
 let (a,b,c):=t
 if 23≤d then (a+(13/285)*c+(-3/23)*(b+(338/855)*c),0,0)
 else if 19≤d then (a+(59/1330)*c,b+(27/70)*c,0)
 else (a,b,c)
private theorem Bv (d : ℕ) (a b c : ℚ) :
 let (a', b', c') := Bi d (a, b, c)
 Ba d a b c = Ba d a' b' c':=by
 unfold Bi
 by_cases h23:23≤d
 · simp only[h23,↓reduceIte,Ba,zero_smul,MQ]
   have s23:A^(d-23)*((39:ℚ)•A^23+(338:ℚ)•(A^18*E) +
    (-855:ℚ)•(A^14*S))=0:= by rw[Eo,MM]
   have su:A^(d-23)*((3:ℚ)•A^23+(23:ℚ)•(A^18*E))=0:= by
    rw[Ep,MM]
   simp only[MN,ME,← MI,← MU,
    show d-23+23=d by omega,show d-23+18=d-5 by omega,
    show d-23+14=d-9 by omega] at s23 su
   have h0:(c/855)•((39:ℚ)•A^d+(338:ℚ)•(A^(d-5)*E) +(-855:ℚ)•(A^(d-9)*S)) -
    ((b+338/855*c)/23)•((3:ℚ)•A^d+(23:ℚ)•(A^(d-5)*E))=0:= by
    rw[s23,su,MG,MG,sub_self]
   symm;rw[← sub_eq_zero,Ek,← h0,Ek];module
 · by_cases h19:19≤d
   · simp only[h23,h19,↓reduceIte,Ba,zero_smul,MQ]
     have s19:A^(d-19)*((59:ℚ)•A^19+(513:ℚ)•(A^14*E) +
      (-1330:ℚ)•(A^10*S))=0:= by rw[En,MM]
     simp only[MN,ME,← MI,← MU,
      show d-19+19=d by omega,show d-19+14=d-5 by omega,
      show d-19+10=d-9 by omega] at s19
     have h0:(c/1330)•((59:ℚ)•A^d+(513:ℚ)•(A^(d-5)*E) +
      (-1330:ℚ)•(A^(d-9)*S))=0:= by rw[s19,MG]
     symm;rw[← sub_eq_zero,Ek,← h0];module
   · simp[h23,h19]
private theorem Bq (d : ℕ) (a₁ b₁ c₁ a₂ b₂ c₂ : ℚ) : Ba d a₁ b₁ c₁ + Ba d a₂ b₂ c₂ = Ba
 d (a₁ + a₂) (b₁ + b₂) (c₁ + c₂):=by unfold Ba;module
private theorem Bw (q : ℚ) (d : ℕ) (a b c : ℚ) : q • Ba d a b c = Ba d (q * a) (q * b)
 (q * c):=by unfold Ba;module
private def Bb (d : ℕ) (x y : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ:=
 let (a₁,b₁,c₁):=x;let (a₂,b₂,c₂):=y
 let uv:=b₁*c₂+c₁*b₂
 Bi d
  (a₁*a₂+(-2/3)*b₁*b₂+(3/2)*uv+(118/5)*c₁*c₂,
   a₁*b₂+b₁*a₂-6*b₁*b₂+13*uv+(1026/5)*c₁*c₂,
   a₁*c₂+c₁*a₂+(50/3)*b₁*b₂-33*uv-532*c₁*c₂)
private theorem Br (d₁ d₂ : ℕ) (a₁ b₁ c₁ a₂ b₂ c₂ : ℚ) (hb₁ : b₁ = 0 ∨ 5 ≤ d₁) (hc₁ : c₁ = 0
 ∨ 9 ≤ d₁) (hb₂ : b₂ = 0 ∨ 5 ≤ d₂) (hc₂ : c₂ = 0 ∨ 9 ≤ d₂) :
 let (a, b, c) := Bb (d₁ + d₂) (a₁, b₁, c₁) (a₂, b₂, c₂)
 Ba d₁ a₁ b₁ c₁ * Ba d₂ a₂ b₂ c₂ = Ba (d₁ + d₂) a b c:=by
 have hm:=Ea d₁ d₂ a₁ b₁ c₁ a₂ b₂ c₂ hb₁ hc₁ hb₂ hc₂
 have huv:(b₁*c₂+c₁*b₂)•(A^(d₁+d₂-14)*(E*S)) =((3/2)*(b₁*c₂+c₁*b₂))•A^(d₁+d₂) +
  (13*(b₁*c₂+c₁*b₂))•(A^(d₁+d₂-5)*E) +
  (-33*(b₁*c₂+c₁*b₂))•(A^(d₁+d₂-9)*S):= by
  by_cases h14:14≤d₁+d₂
  · rw[Ef];simp only[MN,ME,← MI,← MU,MH,MC,
     show d₁+d₂-14+14=d₁+d₂ by omega,show d₁+d₂-14+9=d₁+d₂-5 by omega,
     show d₁+d₂-14+5=d₁+d₂-9 by omega];module
  · have :b₁*c₂+c₁*b₂=0:= by
     have p1:b₁*c₂=0:= by
      rcases hb₁ with rfl | _;(· simp);rcases hc₂ with rfl | _;(· simp);omega
     have p2:c₁*b₂=0:= by
      rcases hc₁ with rfl | _;(· simp);rcases hb₂ with rfl | _;(· simp);omega
     rw[p1,p2,MQ]
    simp[this]
 have hvv:(c₁*c₂)•(A^(d₁+d₂-18)*S^2) =((118/5)*c₁*c₂)•A^(d₁+d₂) +
  ((1026/5)*c₁*c₂)•(A^(d₁+d₂-5)*E) +
  (-532*c₁*c₂)•(A^(d₁+d₂-9)*S):= by
  rcases hc₁ with rfl | _;· simp
  rcases hc₂ with rfl | _;· simp
  rw[Eg];simp only[MN,ME,← MI,← MU,MH,MC,
   show d₁+d₂-18+18=d₁+d₂ by omega,show d₁+d₂-18+13=d₁+d₂-5 by omega,
   show d₁+d₂-18+9=d₁+d₂-9 by omega];module
 unfold Ba;rw[hm,huv,hvv]
 have hr:=Bv (d₁+d₂) (a₁*a₂+(-2/3)*b₁*b₂+(3/2)*(b₁*c₂+c₁*b₂)+(118/5)*c₁*c₂)
  (a₁*b₂+b₁*a₂-6*b₁*b₂+13*(b₁*c₂+c₁*b₂)+(1026/5)*c₁*c₂)
  (a₁*c₂+c₁*a₂+(50/3)*b₁*b₂-33*(b₁*c₂+c₁*b₂)-532*c₁*c₂)
 refine Eq.trans ?_ hr;unfold Ba;simp only[Algebra.smul_def];push_cast;ring1
section
open U (b l)
private def i : U (ℤ × ℤ × ℤ) := b (b (b (b (b (l (945, 0, 0)) (l (68012054448660,
 589778377493760,-1497466956585600))) (b (l (-5081580,-40007520,0)) (l (2308843051491060,0,0))))
 (b (b (l (3780,0,0)) (l (-4469112833518620,-34254984346984800,0))) (l (-10854432540,
 -93319989840,223701231600)))) (b (b (b (l (-1260,0,0)) (l (7631377321798188,
 66396286257343056,-172968957918353520))) (b (l (-73607940,-720135360,3472081200)) (l
 (91997678846159100,0,0)))) (b (b (l (132300,1224720,0)) (l (-108893962033436916,
 -834686803298823552,0))) (l (1475556970356,12847818935952,-33712866827640))))) (b (b (b (b
 (l (0,0,0)) (l (658970896141152,5725318046903784,-14758867170182520))) (b (l (-23866920,
 -205752960,347208120)) (l (16365042947516760,0,0)))) (b (b (l (32760,204120,0)) (l
 (-24348631427484840,-186596176785379200,0))) (l (59297562324,525457420488,-1571091942420)))) (b
 (b (b (l (0,0,0)) (l (-605874580403400,-4647006987386400,0))) (b (l (-1049007960,
 -9393296220,31372733700)) (l (454924045715794200,0,0)))) (b (b (l (-343980,-2143260,0)) (l
 (177487660488600,0,0))) (l (12270237852600,106534596168000,-273079186380000)))))
end
section
open U (b l)
private def CC : U (ℤ × ℤ × ℤ) := b (b (b (b (b (l (945, 0, 0)) (l (20485780,
 178563840,-470870400))) (b (l (3220,23520,0)) (l (73780,0,0)))) (b (b (l (-140,0,0)) (l
 (10016260,76744800,0))) (l (-253820,-2162160,4712400)))) (b (b (b (l (280,0,0)) (l
 (574965916,5001946992,-13018476240))) (b (l (-17780,-141120,176400)) (l (-707700,0,0)))) (b
 (b (l (700,5040,0)) (l (-234282692,-1796049024,0))) (l (-1582028,-13789776,36156120))))) (b
 (b (b (b (l (630,0,0)) (l (128183384,1116133368,-2923206440))) (b (l (0,0,17640)) (l (0,0,
 0)))) (b (b (l (0,840,0)) (l (0,0,0))) (l (-751212,-6510504,16276260)))) (b (b (l (0,0,0))
 (b (l (-75600,-623700,1039500)) (l (0,0,0)))) (b (b (l (2100,14700,0)) (l (0,0,0))) (l (0,
 0,0)))))
end
section
open U (b l)
private def Ah : U ℤ := b (b (b (b (b (l 45885) (l 3975063435)) (b (l 5551213185)
 (l 218295))) (b (b (l 171380475) (l 86746455)) (l 13205326743))) (b (b (b (l 7249830)
 (l 2037569310)) (b (l 11390951250) (l 2646))) (b (b (l 1430841132) (l (-8824410))) (l
 8938214460)))) (b (b (b (b (l 825930) (l 2680509930)) (b (l 8566270650) (l 27342))) (b
 (b (l 551556054) (l 7965360)) (l 11595561642))) (b (b (b (l 41296500) (l 312467190)) (b
 (l 13139775432) (l 196))) (b (b (l 3070587492) (l 1375920)) (l 6149874780))))
end
section
open U (b l)
private def Ai : U ℤ := b (b (b (b (b (l 0) (l 4017323520)) (b (l 69928740) (l
 0))) (b (b (l 0) (l (-133446690))) (l 828572976))) (b (b (b (l 0) (l 10671015600)) (b
 (l 418471200) (l 0))) (b (b (l 2863224) (l (-121411710))) (l 816018840)))) (b (b (b (b
 (l 0) (l 7574328720)) (b (l 197121960) (l 0))) (b (b (l 220248) (l (-165068010))) (l
 782541144))) (b (b (b (l 0) (l (-2477790))) (b (l 677923344) (l 0))) (b (b (l 17729964)
 (l 0)) (l 1673884800))))
end
section
open U (b l)
private def Aj : U ℤ := b (b (b (b (b (l 0) (l (-8344646100))) (b (l 0) (l 0)))
 (b (b (l 0) (l 0)) (l 620548740))) (b (b (b (l 0) (l (-27104269500))) (b (l 31935960)
 (l 0))) (b (b (l 0) (l 0)) (l 1181079900)))) (b (b (b (b (l 0) (l (-18358588500))) (b
 (l 2569560) (l 0))) (b (b (l 0) (l 0)) (l 1261470420))) (b (b (b (l 0) (l 0)) (b (l
 184090620) (l 0))) (b (b (l 0) (l 0)) (l (-1522464300)))))
end
private def Bj (d : ℕ) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ:=
 let (a0,b0,c0):=t
 let a:=275310*a0;let b:=275310*b0;let c:=275310*c0
 if ble 23 d then
  let b1:=b+(c/855)*338
  (a+(c/285)*13-(b1/23)*3,0,0)
 else if ble 19 d then
  (a+(c/1330)*59,b+(c/70)*27,0)
 else (a,b,c)
private def Bc (d : ℕ) (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ:=
 let (a₁,b₁,c₁):=x;let (a₂,b₂,c₂):=y
 let uv:=b₁*c₂+c₁*b₂
 Bj d
  (30*a₁*a₂-20*b₁*b₂+45*uv+708*c₁*c₂,
   30*(a₁*b₂+b₁*a₂)-180*b₁*b₂+390*uv+6156*c₁*c₂,
   30*(a₁*c₂+c₁*a₂)+500*b₁*b₂-990*uv-15960*c₁*c₂)
private theorem Bl (d : ℕ) (a b c : ℤ) :
 let (ra, rb, rc) := Bj d (a, b, c);let (qa, qb, qc) := Bi d (a, b, c)
 ((ra : ℚ), (rb : ℚ), (rc : ℚ)) = (275310 * qa, 275310 * qb, 275310 * qc):=by
 have hd1:(285:ℤ)∣275310*c:=⟨966*c,by ring1⟩
 have hd2:(855:ℤ)∣275310*c:=⟨322*c,by ring1⟩
 have hd3:(23:ℤ)∣275310*b+275310*c/855*338:= by
  rw[show 275310*c=855*(322*c) by ring1,Int.mul_ediv_cancel_left _ (by norm_num)]
  exact⟨11970*b+14*c*338,by ring1⟩
 have hd4:(1330:ℤ)∣275310*c:=⟨207*c,by ring1⟩
 have hd5:(70:ℤ)∣275310*c:=⟨3933*c,by ring1⟩
 unfold Bj Bi
 by_cases h23:23≤d
 · simp only[LF.2 h23,h23,↓reduceIte,Prod.mk.injEq]
   refine⟨?_,by norm_num,by norm_num⟩
   simp only[Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    Int.cast_div hd1 (by norm_num:((285:ℤ):ℚ)≠0),Int.cast_div hd3 (by norm_num:((23 :
     ℤ):ℚ)≠0),
    Int.cast_div hd2 (by norm_num:((855:ℤ):ℚ)≠0)];ring1
 · have hb23:ble 23 d=false:=LH.2 fun h=>h23 (LF.1 h)
   by_cases h19:19≤d
   · simp only[hb23,h23,LF.2 h19,h19,↓reduceIte,Prod.mk.injEq,
      false_eq_true]
     refine⟨?_,?_,by norm_num⟩
     · push_cast[Int.cast_div hd4 (by norm_num:((1330:ℤ):ℚ)≠0)];ring1
     · push_cast[Int.cast_div hd5 (by norm_num:((70:ℤ):ℚ)≠0)];ring1
   · have hb19:ble 19 d=false:=LH.2 fun h=>h19 (LF.1 h)
     simp[hb23,h23,hb19,h19]
private theorem Bf (d : ℕ) (x y : ℤ × ℤ × ℤ) :
 let (ra, rb, rc) := Bc d x y
 (8259300 : ℚ) • Ba d (Bb d (x.1, x.2.1, x.2.2) (y.1, y.2.1, y.2.2)).1 (Bb d (x.1,
  x.2.1, x.2.2) (y.1, y.2.1, y.2.2)).2.1 (Bb d (x.1, x.2.1, x.2.2) (y.1, y.2.1, y.2.2)).2.2 =
 Ba d ra rb rc:=by
 rcases x with ⟨a₁,b₁,c₁⟩;rcases y with ⟨a₂,b₂,c₂⟩
 unfold Bc;have hs:=Bl d
  (30*a₁*a₂-20*b₁*b₂+45*(b₁*c₂+c₁*b₂)+708*c₁*c₂)
  (30*(a₁*b₂+b₁*a₂)-180*b₁*b₂+390*(b₁*c₂+c₁*b₂)+6156*c₁*c₂)
  (30*(a₁*c₂+c₁*a₂)+500*b₁*b₂-990*(b₁*c₂+c₁*b₂)-15960*c₁*c₂)
 rcases hr:Bj d _ with ⟨ra,rb,rc⟩;rw[hr] at hs
 have hlin :∀ d (p q r:ℚ),Bi d (30*p,30*q,30*r) =(30*(Bi d (p,q,r)).1,30*(Bi d (p,q,
  r)).2.1,
   30*(Bi d (p,q,r)).2.2):=fun d p q r=>by
  unfold Bi;split_ifs<;>ext<;>dsimp<;>ring1
 unfold Bb
 set x1:ℚ:=(a₁:ℚ)*a₂+(-2/3)*b₁*b₂+(3/2)*(b₁*c₂+c₁*b₂) +(118/5)*c₁*c₂
 set x2:ℚ:=(a₁:ℚ)*b₂+b₁*a₂-6*b₁*b₂+13*(b₁*c₂+c₁*b₂) +(1026/5)*c₁*c₂
 set x3:ℚ:=(a₁:ℚ)*c₂+c₁*a₂+(50/3)*b₁*b₂-33*(b₁*c₂+c₁*b₂) - 532*c₁*c₂;dsimp only
 rcases hq:Bi d (x1,x2,x3) with ⟨qa,qb,qc⟩;dsimp only
 rcases hq30:Bi d ((30*a₁*a₂-20*b₁*b₂+45*(b₁*c₂+c₁*b₂) +
  708*c₁*c₂:ℤ),_,_) with ⟨sa,sb,sc⟩
 rw[hq30] at hs
 have h30:(sa,sb,sc)=(30*qa,30*qb,30*qc):= by
  rw[← hq30];have heq:=hlin d x1 x2 x3;rw[hq] at heq;rw[← heq];congr 1;simp only[x1,x2,x3,
    Prod.mk.injEq]
  exact⟨by push_cast;ring1,by push_cast;ring1,by push_cast;ring1⟩
 simp only[Prod.mk.injEq] at hs h30;rw[hr];dsimp only
 rw[Bw,show (ra:ℚ)=8259300*qa by linarith [hs.1,h30.1],
  show (rb:ℚ)=8259300*qb by linarith [hs.2.1,h30.2.1],
  show (rc:ℚ)=8259300*qc by linarith [hs.2.2,h30.2.2]]
private def Km (x y : ℤ × ℤ × ℤ) : Bool:=LV x.1 y.1&&LV x.2.1 y.2.1&&LV x.2.2 y.2.2
private def Ka (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ:=(x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
private def g (c : ℤ) (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ:=(c*x.1,c*x.2.1,c*x.2.2)
private def Jv (f : ℕ → ℤ × ℤ × ℤ) (lo : ℕ) : ℕ → ℤ × ℤ × ℤ
 | 0 => (0, 0, 0)
 | n+1 => Ka (Jv f lo n) (f (lo+n))
private def K1 (f : ℕ → ℤ × ℤ × ℤ) : ℕ → ℕ → ℕ → ℤ × ℤ × ℤ
 | 0, lo, n => Jv f lo n
 | d+1,lo,n =>
   cond (beq n 0) (0,0,0)
     (cond (beq n 1) (f lo)
       (let h:=n/2
        Ka (K1 f d lo h) (K1 f d (lo+h) (n-h))))
private def Jy (f : ℕ → ℤ × ℤ × ℤ) (n : ℕ) : ℤ × ℤ × ℤ:=K1 f 5 0 n
private theorem Kn (x y : ℤ × ℤ × ℤ) : Km x y = true ↔ x = y:=by
 rcases x with ⟨a,b,c⟩;rcases y with ⟨a',b',c'⟩;simp[Km,Bool.and_eq_true,LW,and_assoc]
private theorem Jw (d : ℕ) (f : ℕ → ℤ × ℤ × ℤ) (lo : ℕ) : ∀ n : ℕ, Ba d ((Jv f lo
 n).1) ((Jv f lo n).2.1) ((Jv f lo n).2.2) = ∑ k ∈ range n, Ba d ((f (lo + k)).1) ((f
 (lo + k)).2.1) ((f (lo + k)).2.2)
 | 0 => by simp [Jv, Ba]
 | n + 1 => by
   rw[Jv,M6,← Jw d f lo n];simp only[Ka,Int.cast_add,Bq]
private theorem K2 (d : ℕ) (f : ℕ → ℤ × ℤ × ℤ) : ∀ dep n lo : ℕ, Ba d ((K1 f dep
 lo n).1) ((K1 f dep lo n).2.1) ((K1 f dep lo n).2.2) = ∑ k ∈ range n, Ba d ((f (lo
 + k)).1) ((f (lo + k)).2.1) ((f (lo + k)).2.2)
 | 0, n, lo => Jw d f lo n
 | _ + 1, 0, _ => by simp [K1, Ba]
 | _ + 1, 1, lo => by
   simp only[K1,show beq 1 0=false from rfl,show beq 1 1=true from rfl,
    Bool.cond_true,Bool.cond_false,range_one,sum_singleton,Nat.add_zero]
 | dep+1,n+2,lo => by
   have hsum:(n+2)/2+(n+2-(n+2)/2)=n+2:= by omega
   simp only[K1,show beq (n+2) 0=false from rfl,show beq (n+2) 1=false from rfl,
    Bool.cond_false,Ka,Int.cast_add,← Bq]
   rw[K2 d f dep ((n+2)/2) lo,K2 d f dep (n+2-(n+2)/2) (lo+(n+2)/2)]
   simp_rw[Nat.add_assoc];rw[← sum_range_add,hsum]
private theorem Jz (d : ℕ) (f : ℕ → ℤ × ℤ × ℤ) (n : ℕ) : Ba d ((Jy f n).1)
 ((Jy f n).2.1) ((Jy f n).2.2) = ∑ k ∈ range n, Ba d ((f k).1) ((f k).2.1) ((f
 k).2.2):=by simpa only[Jy,Nat.zero_add] using K2 d f 5 n 0
private theorem Dy {c : ℚ} (hc : c ≠ 0) {x y : D} (h : c • x = c • y) : x = y :=
 smul_right_injective D hc h
private def J (d : ℕ) (t : ℤ × ℤ × ℤ) : D := Ba d t.1 t.2.1 t.2.2
private def Kh (d : ℕ) (t : ℤ × ℤ × ℤ) : Prop := (t.2.1 = 0 ∨ 5 ≤ d) ∧ (t.2.2 = 0 ∨ 9 ≤ d)
private theorem Ki (t : ℕ → ℤ × ℤ × ℤ) (hb : W 28 (fun k => (ble 5 k || LV
 (t k).2.1 0) && (ble 9 k || LV (t k).2.2 0)) = true) {k : ℕ} (hk : k < 28) : Kh k (t
 k):=by
 rcases LG.1 (A4 hb k hk) with ⟨h1,h2⟩
 exact⟨(or_eq_true_iff.1 h1).elim (Or.inr ∘ LF.1) (Or.inl ∘ (LW _ _).mp),
  (or_eq_true_iff.1 h2).elim (Or.inr ∘ LF.1) (Or.inl ∘ (LW _ _).mp)⟩
private theorem Cs {k : ℕ} (hk : k < 28) : Kh k (i.z k) :=
 Ki i.z rfl hk
private theorem CE {k : ℕ} (hk : k < 28) : Kh k (CC.z k) :=
 Ki CC.z rfl hk
private def Ak (k : ℕ) : ℤ × ℤ × ℤ := (Ah.z k, Ai.z k, Aj.z k)
private theorem Al {k : ℕ} (hk : k < 28) : Kh k (Ak k) :=
 Ki Ak rfl hk
private theorem Bm (d : ℕ) (x y : ℤ × ℤ × ℤ) : J d (Ka x y) = J d x + J d
 y:=by simp only[J,Ka,Int.cast_add,Bq]
private theorem Bp (d : ℕ) (c : ℤ) (x : ℤ × ℤ × ℤ) : J d (g c x) = (c : ℚ) •
 J d x:=by simp only[J,g,Int.cast_mul,Bw]
private theorem EL (q : ℚ) (x : D) : (-q) • x = -(q • x):=by
 simp only[Algebra.smul_def,map_neg,neg_mul]
private theorem Em (f : ℕ → ℚ) (g : ℕ → D) : ∀ n : ℕ, -(∑ j ∈ range n, (-f j) • g j) =
 ∑ j ∈ range n, f j • g j
 | 0 => by simp
 | n + 1 => by
   rw[M6,M6,EL,neg_add_rev,neg_neg,MP,Em f g n]
private theorem K0 (d : ℕ) (f : ℕ → ℤ × ℤ × ℤ) (n : ℕ) : J d (Jy f n) = ∑ j
 ∈ range n, J d (f j) :=
 Jz d f n
private theorem Bk (d : ℕ) (s : ℤ × ℤ × ℤ) : (275310 : ℚ) • J d s = J d (Bj
 d s):=by
 rcases s with ⟨a,b,c⟩;have hr:=Bv d a b c;have hz:=Bl d a b c
 rcases hq:Bi d (a,b,c) with ⟨qa,qb,qc⟩;rcases hk:Bj d (a,b,c) with ⟨ra,rb,rc⟩
 rw[hq] at hr hz;rw[hk] at hz;simp only[Prod.mk.injEq] at hz;unfold J;rw[hr,Bw,hz.1,hz.2.1,hz.2.2]
private theorem Bu (m : ℕ) (sc : ℤ) (s tgt : ℤ × ℤ × ℤ) (hchk : Km (Bj m s)
 (g (275310 * sc) tgt) = true) : J m s = (sc : ℚ) • J m tgt :=
 Dy (by norm_num : (275310 : ℚ) ≠ 0) (by
  rw [Bk, (Kn _ _).mp hchk, Bp, Int.cast_mul, mul_smul]; rfl)
private theorem Be {d₁ d₂ d : ℕ} (hd : d₁ + d₂ = d) {x y : ℤ × ℤ × ℤ} (hx : Kh d₁
 x) (hy : Kh d₂ y) : (8259300 : ℚ) • (J d₁ x * J d₂ y) = J d (Bc d x y):=by
 subst hd
 have hm:=Br d₁ d₂ x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2
  (hx.1.imp (fun h=>by simp[h]) id) (hx.2.imp (fun h=>by simp[h]) id)
  (hy.1.imp (fun h=>by simp[h]) id) (hy.2.imp (fun h=>by simp[h]) id)
 dsimp only at hm;unfold J;rw[hm];exact Bf (d₁+d₂) x y
private theorem Bd {d₁ d₂ d : ℕ} (hd : d₁ + d₂ = d) {x y : ℤ × ℤ × ℤ} (hx : Kh d₁ x)
 (hy : Kh d₂ y) : Kh d (Bc d x y):=by
 by_cases h9:9≤d;· exact⟨Or.inr (by omega),Or.inr h9⟩
 rcases x with ⟨a₁,b₁,c₁⟩;rcases y with ⟨a₂,b₂,c₂⟩
 rcases hx.2.resolve_right (by omega) with rfl;rcases hy.2.resolve_right (by omega) with rfl
 have hb23:ble 23 d=false:=
  LH.2 fun h=>by have :=LF.1 h;omega
 have hb19:ble 19 d=false:=
  LH.2 fun h=>by have :=LF.1 h;omega
 by_cases h5:5≤d
 · have hbb:b₁*b₂=0:= by
    rcases hx.1 with rfl | _;· simp
    rcases hy.1 with rfl | _;· simp
    omega
   exact⟨Or.inr h5,Or.inl (by simp[Bc,Bj,hb23,hb19,MI,hbb])⟩
 · rcases hx.1.resolve_right (by omega) with rfl;rcases hy.1.resolve_right (by omega) with rfl
   exact⟨Or.inl (by simp[Bc,Bj,hb23,hb19]),
    Or.inl (by simp[Bc,Bj,hb23,hb19])⟩
private theorem Bs (k : ℕ) (a b c : ℤ) (hb : b = 0 ∨ 5 ≤ k) (hc : c = 0 ∨ 9 ≤ k) : A *
 Ba k a b c = Ba (k + 1) a b c:=by
 unfold Ba;simp only[MN,ME,← MI,← MT]
 refine LU (· + ·) (LU (· + ·) rfl ?_) ?_
 · rcases hb with rfl | _;· simp
   · rw[show k-5+1=k+1-5 by omega]
 · rcases hc with rfl | _;· simp
   · rw[show k-9+1=k+1-9 by omega]
private theorem Bo {k m : ℕ} (hk : k ≤ m) {t : ℤ × ℤ × ℤ} (ht : Kh k t) : A ^ (m -
 k) * J k t = J m t:=by
 unfold J Ba;simp only[MN,ME,← MI,← MU,
  show m-k+k=m by omega]
 refine LU (· + ·) (LU (· + ·) rfl ?_) ?_
 · rcases ht.1 with h | _;· simp[h]
   · rw[show m-k+(k-5)=m-5 by omega]
 · rcases ht.2 with h | _;· simp[h]
   · rw[show m-k+(k-9)=m-9 by omega]
private theorem Bn {k m : ℕ} (hk : k < m) {t : ℤ × ℤ × ℤ} (ht : Kh k t) : A ^ (m - k
 - 1) * J (k + 1) t = J m t:=by
 rw[show m-k-1=m-(k+1) by omega]
 exact Bo (by omega) ⟨ht.1.imp id (by omega),ht.2.imp id (by omega)⟩
private def Mc (k : ℕ) : ℤ := if beq (k % 2) 0 then 1 else -1
private theorem EJ (k : ℕ) : (-1 : ℚ) ^ k = (Mc k : ℚ):=by
 unfold Mc;rcases LP k with h | h<;>
  (rw[← LR k 2,h];simp[MU,pow_mul])
private def LY : ℤ → ℤ
 | .ofNat 0 => 0 | .ofNat (n + 1) => .ofNat (n + 1)
 | .negSucc 0 => .negSucc 0 | .negSucc (n+1)=>.negSucc (n+1)
private def Hz (k : ℕ) (t : ℤ × ℤ × ℤ) : ℕ × ℤ × ℤ × ℤ:=
 match LY t.1,LY t.2.1,LY t.2.2 with | a,b,c=>(k,a,b,c)
private theorem I0 (k : ℕ) (t : ℤ × ℤ × ℤ) : Hz k t = (k, t):=by
 have hz:∀ v:ℤ,LY v=v:= by rintro ((_ | _) | (_ | _))<;>rfl
 rcases t with ⟨a,b,c⟩;simp[Hz,hz]
private def Hs (k : ℕ) : ℤ := 275310 * (41296500 : ℤ) ^ k
private def BM : ℕ → ℤ × ℤ × ℤ
 | 0 => (15, 0, 0) | 1 => (78, 486, 0) | 2 => (3150, 29160, 0)
 | 3 => (-181485,-1428840,0) | 4=>(-13530,-116640,196830)
 | 5 => (-258438870,-2221904520,5326219800) | _=>(0,0,0)
private def Ho : ℕ → A0 → ℕ × ℤ × ℤ × ℤ
 | d, .l c => Hz 0 (Bj d (c, 0, 0))
 | d,.b x y =>
     let (kx,tx):=Ho d x;let (ky,ty):=Ho d y
     cond (ble kx ky)
       (Hz ky (Ka (g ((41296500:ℤ)^(ky-kx)) tx) ty))
       (Hz kx (Ka tx (g ((41296500:ℤ)^(kx-ky)) ty)))
 | d,.z i x =>
     let (kx,tx):=Ho (d-m i) x
     Hz (kx+1) (Bc d (BM i) tx)
private theorem Hp : ∀ (d : ℕ) (e : A0), Hr d e = true → (Hs (Ho d
 e).1 : ℚ) • j BC e = J d (Ho d e).2 ∧ Kh d (Ho d e).2
 | d, .l c, hh => by
   simp only[Ho,I0,Hs,MV,MK,Int.cast_ofNat,j]
   have h0:(c:D)=J d (c,0,0):= by
     rcases (by simpa[Hr,Bool.or_eq_true,LW,Nat.beq_eq] using hh:c=0∨d=0)
       with rfl | rfl<;>simp[J,Ba,Ec]
   refine⟨h0 ▸ Bk d (c,0,0),?_,?_⟩
   · by_cases h:5≤d;· exact Or.inr h
     have b1:ble 23 d=false:=LH.2 (by simp[Nat.ble_eq];omega)
     have b2:ble 19 d=false:=LH.2 (by simp[Nat.ble_eq];omega)
     simp[Bj,b1,b2]
   · by_cases h:9≤d;· exact Or.inr h
     have b1:ble 23 d=false:=LH.2 (by simp[Nat.ble_eq];omega)
     have b2:ble 19 d=false:=LH.2 (by simp[Nat.ble_eq];omega)
     simp[Bj,b1,b2]
 | d,.b x y,hh => by
   rcases LG.1 hh with ⟨hx,hy⟩
   rcases Hp d x hx with ⟨ex,dx⟩;rcases Hp d y hy with ⟨ey,dy⟩
   unfold Ho;rcases qx:Ho d x with ⟨kx,tx⟩;rcases qy:Ho d y with ⟨ky,ty⟩
   rw[qx] at ex dx;rw[qy] at ey dy;dsimp only at ex ey dx dy ⊢
   have hadd:∀ (k:ℕ) (a b:ℤ),(a:ℚ)*Hs kx=Hs k →(b:ℚ)*Hs ky=Hs k →(Hs
    k:ℚ)•(j BC x+j BC y) =J d (Ka (g a tx) (g b ty)) ∧
         Kh d (Ka (g a tx) (g b ty)):=fun k a b ha hb=>
     ⟨by rw[MH,Bm,Bp,Bp,← ex,← ey,MC,MC,
           ha,hb],
      dx.1.elim (fun h1=>dy.1.elim (fun h2=>Or.inl (by simp[Ka,g,h1,h2])) Or.inr)
        Or.inr,
      dx.2.elim (fun h1=>dy.2.elim (fun h2=>Or.inl (by simp[Ka,g,h1,h2])) Or.inr)
        Or.inr⟩
   have hpw:∀ {u v:ℕ},u≤v →
       (((41296500:ℤ)^(v-u):ℤ):ℚ)*Hs u=Hs v:=fun {u v} h=>by
     simp only[Hs,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
     rw[mul_left_comm,← MU,show v-u+u=v by omega]
   by_cases hle:ble kx ky=true
   · rw[hle,Bool.cond_true,I0]
     rw[show ty=g 1 ty by cases ty;simp[g]]
     exact hadd ky ((41296500:ℤ)^(ky-kx)) 1 (hpw (LF.1 hle)) (one_mul _)
   · rw[LH.2 hle,Bool.cond_false,I0]
     have hge:ky≤kx:= by by_contra h;exact hle (LF.2 (by omega))
     rw[show tx=g 1 tx by cases tx;simp[g]]
     exact hadd kx 1 ((41296500:ℤ)^(kx-ky)) (one_mul _) (hpw hge)
 | d,.z i x,hh => by
   simp only[Hr,LG,LF] at hh;rcases hh with ⟨⟨hi6,hid⟩,hx⟩;set di:=m i;set dx:=d-di
   rcases Hp dx x hx with ⟨ex,dtx⟩
   unfold Ho;rcases qx:Ho dx x with ⟨kx,tx⟩
   rw[qx] at ex dtx;dsimp only at ex dtx ⊢;rw[I0];dsimp only
   have hgi:(5:ℚ)•BC i=J di (BM i)∧Kh di (BM i):= by
     have hg:=BJ i hi6
     rcases (show i=0∨i=1∨i=2∨i=3∨i=4∨i=5 by omega) with
       rfl | rfl | rfl | rfl | rfl | rfl<;>
       (simp only[BB,m,BM,di,J,Ba] at hg ⊢;
        refine⟨?_,by simp[Kh]⟩
        rw[hg];norm_num[smul_add,smul_smul])
   refine⟨?_,Bd (by omega:di+dx=d) hgi.2 dtx⟩
   rw[j,show (Hs (kx+1):ℚ)•(BC i*j BC x) =
       (8259300:ℚ)•(((5:ℚ)•BC i)*((Hs kx:ℚ)•j BC x)) by
     simp only[Hs,pow_succ,smul_mul_smul_comm,MC];push_cast;congr 1;ring1,
     hgi.1,ex]
   exact Be (by omega) hgi.2 dtx
private def Hl (d : ℕ) (sc den : ℤ) (e : A0) (tgt : ℤ × ℤ × ℤ) : Bool:=
 let (k,t):=Ho d e
 Hr d e&&Km (g sc t) (g (Hs k*den) tgt)
private theorem Bt (d : ℕ) (sc den : ℤ) (hden : den ≠ 0) {X : D} (e : A0) (tgt :
 ℤ × ℤ × ℤ) (hrel : (den : ℚ) • X = j BC e) (hc : Hl d sc den e tgt = true) : (sc :
 ℚ) • X = J d tgt:=by
 unfold Hl at hc;have hsp:=Hp d e
 rcases hq:Ho d e with ⟨k,t⟩;rw[hq] at hc hsp
 rcases LG.1 hc with ⟨hh,hze⟩;have hs:=(hsp hh).1;dsimp only at hs
 have hk0:((Hs k*den:ℤ):ℚ)≠0:= by
  rw[Int.cast_mul];refine mul_ne_zero ?_ (Int.cast_ne_zero.mpr hden)
  unfold Hs;push_cast;exact mul_ne_zero (by norm_num) (pow_ne_zero k (by norm_num))
 refine Dy hk0 ?_
 rw[← Bp,← (Kn _ _).mp hze,Bp,← hs,← hrel,MC,MC,
  MC];push_cast;congr 1;ring1
private def Bg (sc : ℚ) (F : ℕ → D) (T : ℕ → ℤ × ℤ × ℤ) (k : ℕ) : Prop:=A*(sc•F
 k)=J (k+1) (T k)∧(k≠23∧k≠25→sc•F k=J k (T k))
private theorem Bh {sc : ℚ} {F : ℕ → D} {T : ℕ → ℤ × ℤ × ℤ} {k : ℕ} (hd : Kh k
 (T k)) (h : sc • F k = J k (T k)) : Bg sc F T k :=
 ⟨h ▸ Bs k _ _ _ hd.1 hd.2, fun _ => h⟩
private theorem EW {s1 s2 : ℚ} {F G : ℕ → D} {S T : ℕ → ℤ × ℤ × ℤ} {a b m : ℕ}
 (hab : a + b ≤ m) (hm : m ≤ 27) (ha : a = 23 ∨ a = 25) (hF : Bg s1 F S a) (hG : Bg s2
 G T b) (dS : Kh a (S a)) (dT : Kh b (T b)) (hT0 : b = 0 → a + b < m) : A ^ (m - a - b)
 * ((s1 • F a) * (s2 • G b)) = J (m - b) (S a) * J b (T b):=by
 have hb4:b≤4:= by rcases ha with rfl | rfl<;>omega
 rw[hG.2 ⟨by omega,by omega⟩]
 by_cases hlt:a+b<m
 · rw[← mul_assoc,show A^(m-a-b)*(s1•F a) =
    A^(m-b-a-1)*(A*(s1•F a)) by
    rw[← MI,← pow_succ,show m-b-a-1+1=m-a-b by omega],
    hF.1,Bn (by omega) dS]
 · have hb1:1≤b:= by by_contra h;exact hlt (hT0 (by omega))
   have heh:J b (T b)=A*J (b-1) (T b):= by
    unfold J
    rw[dT.1.resolve_right (by omega),dT.2.resolve_right (by omega),
     Bs (b-1) _ 0 0 (Or.inl rfl) (Or.inl rfl),show b-1+1=b by omega]
   rw[show m-a-b=0 by omega,MV,ML,heh,← MI,mul_comm (s1•F a) A,
    hF.1,show m-b=a by omega]
   rw[show J (a+1) (S a)=A*J a (S a) from
    (Bs a _ _ _ dS.1 dS.2).symm];ring1
private theorem EV {s1 s2 : ℚ} {F G : ℕ → D} {S T : ℕ → ℤ × ℤ × ℤ} {a b m : ℕ} (hab :
 a + b ≤ m) (hm : m ≤ 27) (hF : Bg s1 F S a) (hG : Bg s2 G T b) (dS : Kh a (S a))
 (dT : Kh b (T b)) (hS0 : a = 0 → (b = 23 ∨ b = 25) → a + b < m) (hT0 : b = 0 → (a = 23 ∨ a =
 25) → a + b < m) : (8259300 : ℚ) • (A ^ (m - a - b) * ((s1 • F a) * (s2 • G b))) = J m
 (Bc m (S a) (T b)):=by
 by_cases ha:a=23∨a=25
 · rw[EW hab hm ha hF hG dS dT fun h=>hT0 h ha]
   exact Be (by omega) ⟨dS.1.imp id (by omega),dS.2.imp id (by omega)⟩ dT
 · by_cases hb:b=23∨b=25
   · rw[mul_comm (s1•F a),show m-a-b=m-b-a by omega,
      EW (by omega) hm hb hG hF dT dS (fun h=>by have :=hS0 h hb;omega),
      MJ]
     exact Be (by omega) dS ⟨dT.1.imp id (by omega),dT.2.imp id (by omega)⟩
   · rw[hF.2 ⟨fun h=>ha (Or.inl h),fun h=>ha (Or.inr h)⟩,
      hG.2 ⟨fun h=>hb (Or.inl h),fun h=>hb (Or.inr h)⟩,← MI,
      show m-a-b=m-b-a by omega,Bo (show a≤m-b by omega) dS]
     exact Be (by omega) ⟨dS.1.imp id (by omega),dS.2.imp id (by omega)⟩ dT
private theorem Ed {m n : ℕ} (hnm : n ≤ m) (hm : m ≤ 27) (c : ℕ → ℤ) (cq : ℕ → ℚ) (hc : ∀ j
 < n, (c j : ℚ) = cq j) (hq : ∀ j < n, A * ((35 : ℚ) • F j) = J (j + 1) (i.z j)) : ∑ j
 ∈ range n, cq j • (A ^ (m - j) * ((35 : ℚ) • F j)) = J m (Jy (fun j => g (c
 j) (i.z j)) n):=by
 rw[K0];refine V rfl fun j hj=> ?_
 have hjn:j<n:=LL.1 hj
 rw[show A^(m-j)*((35:ℚ)•F j)=A^(m-j-1)*(A*((35:ℚ)•F j)) by
  rw[← MI,← pow_succ,show m-j-1+1=m-j by omega],
  hq j hjn,Bn (by omega) (Cs (by omega)),← hc j hjn,← Bp]
private theorem Ej {m : ℕ} (hm : 2 ≤ m) (f : ℕ → D) : ∑ j ∈ range (m + 1), f j = (∑ j ∈
 range (m - 1), f j) + f (m - 1) + f m:=by
 conv_lhs=>rw[M6,show m=m-1+1 by omega,M6]
 rw[show m-1+1=m by omega]
private def DM (r : ℕ) : ℤ × ℤ × ℤ:=
 if beq r 0 then (275310*35*36,0,0)
 else let m:=2*r;Bj m (Jy (fun j=>
  g (-(f m j:ℤ)*((2^(m-j):ℕ):ℤ)) (i.z j)) (m+1))
private def C3 (r : ℕ) : ℤ × ℤ × ℤ:=
 let m:=2*r;let cQk:ℤ:=40-((2^m:ℕ):ℤ)
 let e1r:=Ka (g (-35*((3^m:ℕ):ℤ)) (1,0,0)) (Jy (fun j=>
  g (-(f m j:ℤ)*Mc j) (i.z j)) (m-1))
 let tR:=Jy (fun s=>
  g (4*35*30*(f m (2*s):ℤ)*((3^(m-2*s):ℕ):ℤ)) (DM s)) r
 let tRk:=Bj m (Jy (fun j=>
  g (-4*35*30*(f m j:ℤ)*((2^(m-j):ℕ):ℤ)) (i.z j)) (m-1))
 let tQQ:=Jy (fun b=>g (f m b:ℤ) (Jy (fun c=>
  if ble (c+1) (m-1) then
   g (f (m-b) c:ℤ) (Bc m (i.z b) (i.z c))
  else (0,0,0)) (m-b+1))) (m-1)
 let tL:=Bj m (Jy (fun j=>
  g (-35*30*(f m j:ℤ)*(((2^j:ℕ):ℤ)+10*Mc j))
   (i.z j)) (m-1))
 Ka (Ka (Ka tR tRk) (Ka tQQ tL)) (g (35*30*cQk) (Bj m e1r))
private theorem Cu : W 6 (fun idx =>
 let m := 2 * (8 + idx)
 Km (Bj m (Ka (g (-35 * ((3 ^ m : ℕ) : ℤ)) (1, 0, 0)) (Jy (fun k =>
  g (-(f m k : ℤ) * Mc k) (i.z k)) m)))
  (g (275310 * 1) (i.z m))) = true := rfl
private theorem Cw : W 2 (fun idx =>
 let r := 12 + idx; let m := 2 * r
 Km (Bj m (Ka (C3 r) (g (8259300 * 35 * (3 * (m : ℤ) * (32 - ((2 ^ (m -
  1) : ℕ) : ℤ)))) (i.z (m - 1))))) (g (275310 * 0) (0, 0, 0))) = true := rfl
private theorem Cx (idx : ℕ) (hidx : idx < 2) (ih : ∀ y < 2 * (12 + idx) - 1, y ≤ 26 →
 Bg 35 F i.z y) : A * ((35 : ℚ) • F (2 * (12 + idx) - 1)) = J (2 * (12 + idx)
 - 1 + 1) (i.z (2 * (12 + idx) - 1)):=by
 set r:=12+idx;set m:=2*r;rw[show m-1+1=m by omega]
 set K:ℚ:=8259300*35;set M:ℚ:=8259300*35*35;set X1:=A*((35:ℚ)•F (m-1));set X2:=(35:ℚ)•F m
 have hcm1:m.choose (m-1)=m:= by
  rw[← choose_symm (by omega:m-1≤m),show m-(m-1)=1 by omega,
   choose_one_right]
 have hmod:(-1:ℚ)^(m-1)= -1:= by
  rw[show m-1=2*(r-1)+1 by omega,MU,pow_mul];norm_num
 have hmev:(-1:ℚ)^m=1:= by dsimp[m];rw[pow_mul,neg_one_sq,one_pow]
 have hsum1:∀ (sc:ℚ) (c:ℕ→ℤ) (cq:ℕ→ℚ),(∀ j<m-1,(c j:ℚ)= -(sc*cq j))→∀ u:ℤ×ℤ×ℤ,
  u=Bj m (Jy (fun j=>g (c j) (i.z j)) (m-1)) →
  (275310*sc*35)•(∑ j∈range (m+1),cq j•(A^(m-j)*F j)) = -J m u+(275310*sc*cq
   (m-1))•X1+(275310*sc*cq m)•X2:=
  fun sc c cq hcq u hu=>by
   obtain ⟨w,hw⟩:∃ w,w=Jy (fun j=>g (c j) (i.z j)) (m-1):=
    ⟨_,rfl⟩
   have hlo:(275310*sc*35) •
    (∑ j∈range (m-1),cq j•(A^(m-j)*F j))= -J m u:= by
    rw[hu,← hw,← Bk,← smul_neg,hw,
     ← Ed (by omega) (by omega) c (fun j=> -(sc*cq j)) hcq
      (fun j hj=>(ih j hj (by omega)).1)]
    rw[Em (fun j=>sc*cq j)]
    simp only[M8,← ME,MC]
    exact V rfl fun j _=>
     LS (fun q:ℚ=>A^(m-j)*(q•F j)) (by ring1)
   rw[Ej (by omega),MH,MH,hlo,show m-(m-1)=1 by omega,
    Nat.sub_self,pow_one,MV,ML]
   dsimp only[X1,X2];simp only[← ME,MC]
   exact LU (· + ·) (LS (_+ ·) (LS (fun q:ℚ=>A*(q•_)) (by ring1)))
    (LS (fun q:ℚ=>q•_) (by ring1))
 have hr2:∀ s<r,(275310*35:ℚ)•(A^(m-2*s)*DL (2*s)) =
  J m (DM s):=fun s hs=>by
  rcases s with _ | s'
  · have :DL 0=(36:ℚ)•1:= by unfold DL;simp[Algebra.smul_def,map_ofNat]
    simp only[Nat.mul_zero,Nat.sub_zero,this,DM,Nat.beq_refl,↓reduceIte,J,Ba]
    push_cast;simp only[ME,MK,MC];norm_num
  · set s:=s'+1;set k:=2*s
    let cj (j:ℕ):ℤ:= -(f k j:ℤ)*((2^(k-j):ℕ):ℤ)
    have h63:=LS ((35:ℚ)• ·) (EP (r:=s) (by omega))
    rw[smul_zero,smul_add,sum_range_succ,smul_add,Finset.smul_sum,show (∑ j∈range k,
     (35:ℚ)•(((k.choose j:ℚ)*(2:ℚ)^(k-j)) •(A^(k-j)*F j))) =
      -J k (Jy (fun j=>g (cj j) (i.z j)) k) by
      rw[← Ed le_rfl (by omega) cj (fun j=> -((k.choose j:ℚ)*(2:ℚ)^(k-j)))
       (fun j _=>by simp[cj,F8]) (fun j hj=>(ih j (by omega) (by omega)).1)]
      rw[Em (fun j=>(k.choose j:ℚ)*(2:ℚ)^(k-j))]
      simp only[smul_comm (35:ℚ),ME],
     choose_self,Nat.sub_self,pow_zero,pow_zero,one_mul,Nat.cast_one,mul_one,one_smul,
     (ih k (by omega) (by omega)).2 ⟨by omega,by omega⟩] at h63
    have h35:(35:ℚ)•DL k =
     J k (Jy (fun j=>g (cj j) (i.z j)) (k+1)):= by
     rw[K0,M6,← K0]
     rw[Bp,show (cj k:ℚ)= -1 by
      simp[cj,show f k k=1 by rw[F8,choose_self]],
      EL,one_smul]
     exact LJ (by rw[← h63];abel1)
    have hdeg:Kh k (DM s):=
     ⟨by by_cases h:5≤k;(· exact Or.inr h)
         dsimp only[s]
         rcases (show s'=0∨s'=1 by omega) with rfl | rfl<;>exact .inl rfl,
      by by_cases h:9≤k;(· exact Or.inr h)
         dsimp only[s]
         rcases (show s'=0∨s'=1∨s'=2∨s'=3 by omega) with rfl | rfl | rfl | rfl<;>
          exact .inl rfl⟩
    rw[← ME,mul_smul,h35,Bk];exact Bo (by omega) hdeg
 obtain ⟨e1r,he1r⟩:∃ u,u=Ka (g (-35*((3^m:ℕ):ℤ)) (1,0,0))
  (Jy (fun j=>g (-(f m j:ℤ)*Mc j) (i.z j)) (m-1)):=
  ⟨_,rfl⟩
 obtain ⟨uE,huE⟩:∃ u,u=Bj m e1r:=⟨_,rfl⟩
 obtain ⟨uR,huR⟩:∃ u,u=Jy (fun s=>g (4*35*30*(f m (2*s):ℤ)*((3^(m-2*s):ℕ):ℤ))
  (DM s)) r:=⟨_,rfl⟩
 obtain ⟨uG,huG⟩:∃ u,u=Bj m (Jy (fun j=>g (-4*35*30*(f m
  j:ℤ)*((2^(m-j):ℕ):ℤ)) (i.z j)) (m-1)):=
  ⟨_,rfl⟩
 let fc (b c:ℕ):ℤ×ℤ×ℤ:=if ble (c+1) (m-1) then
  g (f (m-b) c:ℤ) (Bc m (i.z b) (i.z c)) else (0,0,0)
 let fb (b:ℕ):ℤ×ℤ×ℤ:=g (f m b:ℤ) (Jy (fc b) (m-b+1))
 obtain ⟨uB,huB⟩:∃ u,u=Jy fb (m-1):=⟨_,rfl⟩
 obtain ⟨uL,huL⟩:∃ u,u=Bj m (Jy (fun j=>g (-35*30*(f m
  j:ℤ)*(((2^j:ℕ):ℤ)+10*Mc j)) (i.z j)) (m-1)):=⟨_,rfl⟩
 obtain ⟨rst,hrst0⟩:∃ u,u=C3 r:=⟨_,rfl⟩
 have he1:(275310:ℚ)•X2=(275310*(m:ℚ))•X1+J m uE:= by
  obtain ⟨v0,hv0⟩:∃ u,u=Bj m (Jy (fun j=>
   g (-(f m j:ℤ)*Mc j) (i.z j)) (m-1)):=⟨_,rfl⟩
  have ho:=LS ((275310*1*35:ℚ)• ·) (EQ (r:=r) (by omega))
  rw[smul_zero,smul_add,hsum1 1 _ (fun j=>(m.choose j:ℚ)*(-1:ℚ)^j)
   (fun j _=>by simp[F8,EJ]) v0 hv0,
   hcm1,hmod,choose_self,hmev] at ho
  have hue:J m uE= -((275310*1*35:ℚ)•((3:ℚ)^m•A^m))+J m v0:= by
   rw[huE,← Bk,he1r,Bm,MH,Bk m (Jy _ _),← hv0]
   refine LS (· +J m v0) ?_
   rw[Bp];simp only[J,Ba,Algebra.smul_def]
   push_cast;simp only[zero_mul,MQ,ML,map_ofNat];ring1
  rw[hue];simp only[MK,mul_neg,Nat.cast_one,EL] at ho ⊢
  exact LJ (by rw[← ho];abel1)
 have hA:M•((4:ℚ)•∑ s∈range (r+1),((m.choose (2*s):ℚ)*(3:ℚ)^(m-2*s))•(A^(m-2*s)*DL (2*s))) =
  J m uR+J m uG+(-8*K*(m:ℚ))•X1+(-4*K)•X2:= by
  have hlo:M•((4:ℚ)•∑ s∈range r,((m.choose (2*s):ℚ)*(3:ℚ)^(m-2*s))•(A^(m-2*s)*DL (2*s))) =
   J m uR:= by
   rw[huR,K0,MC,M8]
   refine V rfl fun s hs=> ?_
   rw[show (M*4:ℚ)•(((m.choose (2*s):ℚ)*(3:ℚ)^(m-2*s)) •(A^(m-2*s)*DL (2*s))) =
    (4*35*30*(m.choose (2*s):ℚ)*(3:ℚ)^(m-2*s)) •
     ((275310*35:ℚ)•(A^(m-2*s)*DL (2*s))) by
    dsimp[M];rw[MC,MC];congr 1;ring1,
    hr2 s (LL.1 hs),← F8,Bp]
   exact LS (· •J m (DM s)) (by push_cast;ring1)
  have h63:=eq_neg_of_add_eq_zero_left (EP (r:=r) (by omega))
  have hhi:=hsum1 (4*35*30) _ (fun j=>(m.choose j:ℚ)*(2:ℚ)^(m-j))
   (fun j _=>by push_cast[F8];ring1) uG huG
  rw[sum_range_succ,smul_add,smul_add,hlo,show 2*r=m from rfl,choose_self,Nat.sub_self,
   pow_zero,pow_zero,one_mul,Nat.cast_one,mul_one,one_smul,h63,smul_neg,smul_neg,show M•((4:ℚ)•∑
   j∈range (m+1),((m.choose j:ℚ)*(2:ℚ)^(m-j))•(A^(m-j)*F j)) =(275310*(4*35*30)*35:ℚ)•∑ j∈range
   (m+1),
    ((m.choose j:ℚ)*(2:ℚ)^(m-j))•(A^(m-j)*F j) by
    dsimp[M];rw[MC];norm_num,
   hhi,hcm1,show m-(m-1)=1 by omega,choose_self,Nat.sub_self,pow_one,pow_zero]
  dsimp only[K];simp only[Algebra.smul_def];push_cast;simp only[map_ofNat];ring1
 have hB:M•(∑ b∈range (m+1),(m.choose b:ℚ)•(F b *∑ c∈range (m-b+1),((m-b).choose
  c:ℚ)•(A^(m-b-c)*F c))) =
  J m uB+(54*K*(m:ℚ))•X1+(54*K)•X2:= by
  have hq27:∀ x:D,x*27=(27:ℚ)•x:=fun x=>by
   rw[Algebra.smul_def,map_ofNat,MJ]
  have ht1:M•((m.choose (m-1):ℚ)•(F (m-1)*∑ c∈range (m-(m-1)+1),((m-(m-1)).choose
   c:ℚ)•(A^(m-(m-1)-c)*F c))) =
   (27*K*(m:ℚ))•X1:= by
   rw[hcm1,show m-(m-1)=1 by omega,M6,sum_range_one]
   simp only[choose_zero_right,choose_self,Nat.sub_zero,Nat.sub_self,pow_one,MV,
    Nat.cast_one,MF,CV,CW,MM,MQ,← MI,hq27,← ME,MC]
   dsimp only[X1,M,K];rw[ME,mul_comm (F (m-1)) A,← ME]
   conv_rhs=>rw[← ME,MC]
   exact LS (fun q:ℚ=>A*(q•F (m-1))) (by ring1)
  have ht2:M•((m.choose m:ℚ)•(F m*∑ c∈range (m-m+1),
   ((m-m).choose c:ℚ)•(A^(m-m-c)*F c)))=(27*K)•X2:= by
   rw[choose_self,Nat.sub_self,sum_range_one]
   simp only[choose_zero_right,Nat.sub_zero,MV,Nat.cast_one,MF,
    CV,hq27,X2,M,K];rw[ME,MK,MC,MC];norm_num
  have hrow:∀ b∈range (m-1),M•((m.choose b:ℚ)•(F b*∑ c∈range (m-b+1),((m-b).choose
   c:ℚ)•(A^(m-b-c)*F c))) =
   J m (fb b)+if b=0 then (27*K*(m:ℚ))•X1+(27*K)•X2 else 0:=
   fun b hb=>by
    have hbm:b<m-1:=LL.1 hb;obtain ⟨sb,hsb⟩:∃ u,u=Jy (fc b) (m-b+1):=⟨_,rfl⟩
    have htc:∀ c∈range (m-b+1),M•(F b*(((m-b).choose c:ℚ)•(A^(m-b-c)*F c))) =
     J m (fc b c)+(if b=0∧c=m-1 then (27*K*(m:ℚ))•X1 else 0) +
      (if b=0∧c=m then (27*K)•X2 else 0):=fun c hc=>by
     have hcb:c≤m-b:=Nat.lt_succ_iff.1 (LL.1 hc)
     by_cases hcm:c<m-1
     · rw[LO (by omega),LO (by omega),MQ,MQ]
       have hfc:fc b c=g (f (m-b) c)
        (Bc m (i.z b) (i.z c)):= by
        simp only[fc,LF.2 hcm,↓reduceIte]
       rw[hfc,Bp,F8,Int.cast_natCast,
        ← EV (by omega) (by omega) (ih b hbm (by omega)) (ih c hcm (by omega))
         (Cs (by omega)) (Cs (by omega))
         (fun h1 h2=>by rcases h2 with rfl | rfl<;>omega)
         (fun h1 h2=>by rcases h2 with rfl | rfl<;>omega),
        ME,smul_comm M,← MI,mul_comm (F b),MI]
       exact LS ((_ :ℚ)• ·) (by
        dsimp[M];simp only[smul_mul_smul_comm,← ME,MC];norm_num)
     · have hfc0:J m (fc b c)=0:= by
        simp[fc,hcm,J,Ba]
       rw[hfc0,MR]
       rcases (show (b=0∧c=m-1)∨(b=0∧c=m)∨(b=1∧c=m-1) by omega)
        with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       · simp only[and_self,↓reduceIte,show ¬(m-1=m) by omega,and_false,MQ,
          Nat.sub_zero,
          hcm1,show m-(m-1)=1 by omega,pow_one,CV,mul_comm (27:D),
          hq27,X1,M,K,← ME,MC]
         exact LS (fun q:ℚ=>A*(q•_)) (by ring1)
       · simp only[and_self,↓reduceIte,show ¬(m=m-1) by omega,and_false,MR,
          Nat.sub_zero,
          choose_self,Nat.sub_self,MV,Nat.cast_one,MF,ML,CV,
          mul_comm (27:D),hq27,X2,M,K,MC];congr 1;ring1
       · simp[CW]
    have hcs:(∑ c∈range (m-b+1),J m (fc b c))=J m sb:= by
     rw[hsb,K0]
    have hfb:(m.choose b:ℚ)•J m sb=J m (fb b):= by
     dsimp only[fb];rw[← hsb,Bp,F8];simp
    rw[EI,smul_comm M,M8,V rfl htc,M7,M7,hcs,MH,MH,hfb,MO]
    refine LS (J m (fb b)+ ·) ?_
    by_cases hb0:b=0
    · subst hb0;simp[show m-1∈range (m+1) from mem_range.mpr (by omega)]
    · simp[hb0]
  have hbs:(∑ b∈range (m-1),J m (fb b))=J m uB:= by
   rw[huB,K0]
  rw[Ej (by omega),MH,MH,ht1,ht2,M8,
   V rfl hrow,M7,hbs,
   Finset.sum_ite_eq' (range (m-1)) 0,LM (LL.2 (by omega))]
  module
 have hC:M•(∑ j∈range (m+1),((m.choose j:ℚ)*((2:ℚ)^j+10*(-1:ℚ)^j))•(A^(m-j)*F j)) = -J m
  uL+(K*(m:ℚ)*((2:ℚ)^(m-1)-10))•X1 +
   (K*((2:ℚ)^m+10))•X2:= by
  have h:=hsum1 (35*30) _ (fun j=>(m.choose j:ℚ)*((2:ℚ)^j+10*(-1:ℚ)^j))
   (fun j _=>by push_cast[F8,EJ];ring1) uL huL
  rw[hcm1,hmod,choose_self,hmev] at h
  convert h using 2
  · dsimp[M];norm_num
  · congr 2;dsimp[K];ring1
  · exact LS (fun q:ℚ=>q•_) (by dsimp[K];ring1)
 have h288:=LS (M• ·) (EO (r:=r) (by omega))
 rw[MG,smul_sub,MH,hA,hB,hC] at h288;set cQk:ℚ:=40-(2:ℚ)^m;set tot:ℚ:=3*(m:ℚ)*(32-(2:ℚ)^(m-1))
 have hrst:J m rst=J m uR+J m uG+J m uB+J m uL +
  (35*30*cQk)•J m uE:= by
  rw[hrst0];dsimp only[C3];rw[← he1r,← huE,← huR,← huG,← huB,← huL]
  simp only[Bm,Bp,cQk,show 2*r=m from rfl,Algebra.smul_def]
  push_cast;simp only[map_ofNat];ring1
 have he1':(35*30*cQk)•J m uE =
  (K*cQk)•X2-(K*cQk*(m:ℚ))•X1:= by
  rw[eq_sub_of_add_eq' he1.symm,smul_sub,MC,MC]
  dsimp only[K,X2];simp only[Algebra.smul_def];push_cast;simp only[map_ofNat];ring1
 have htot:(-8*K*(m:ℚ)+54*K*(m:ℚ)-K*(m:ℚ)*((2:ℚ)^(m-1)-10) +
  K*cQk*(m:ℚ))=K*tot:= by
  dsimp only[cQk,tot]
  rw[show (2:ℚ)^m=2*(2:ℚ)^(m-1) by
   conv_lhs=>rw[show m=m-1+1 by omega,MT]];ring1
 have hcomb:J m rst+(K*tot)•X1=0:= by
  conv_lhs=>rw[← sub_zero (J m rst+_),← h288]
  rw[hrst,he1',← htot];dsimp only[cQk,K];simp only[Algebra.smul_def];push_cast;simp
    only[map_ofNat];ring1
 have hz0:=Bu m 0 (Ka rst (g (8259300*35*(3*(m:ℤ)*(32-((2^(m-1):ℕ):ℤ))))
   (i.z (m-1)))) (0,0,0) (by rw[hrst0];exact A4 Cw idx hidx)
 rw[Bm,Bp,Int.cast_zero,zero_smul,
  show ((8259300*35*(3*(m:ℤ)*(32-((2^(m-1):ℕ):ℤ))):ℤ):ℚ)=K*tot by
   dsimp[K,tot];push_cast;ring1] at hz0
 have hne:K*tot≠0:= by
  dsimp[K,tot,m,r];rcases (show idx=0∨idx=1 by omega) with rfl | rfl<;>norm_num
 exact Dy hne (add_left_cancel (hcomb.trans hz0.symm))
private theorem Co : Hl 17 35 45 AN (i.z 17) = true := rfl
private theorem Cp : Hl 18 35 450 AO (i.z 18) = true := rfl
private theorem Cq : Hl 19 35 10 AP (i.z 19) = true := rfl
private theorem Cr : Hl 21 35 900 AQ (i.z 21) = true := rfl
private theorem Cv (d : ℕ) (hd : d ≤ 26) : Bg 35 F i.z d:=by
 induction d using Nat.strong_induction_on with
 | h d ih =>
   have hev:∀ idx<6,d=2*(8+idx)→(35:ℚ)•F d=J d (i.z d):= by
     intro idx hidx rfl;set r:=8+idx;set m:=2*r
     have ho:=LS ((35:ℚ)• ·) (EQ (r:=r) (by omega))
     let cj (k:ℕ):ℤ:= -(f m k:ℤ)*Mc k
     rw[smul_zero,smul_add,sum_range_succ,smul_add,Finset.smul_sum,show (∑ k∈range m,
      (35:ℚ)•(((m.choose k:ℚ)*(-1:ℚ)^k) •(A^(m-k)*F k))) =
         -J m (Jy (fun k=>g (cj k) (i.z k)) m) by
         rw[← Ed le_rfl (by omega) cj (fun k=> -((m.choose k:ℚ)*(-1:ℚ)^k))
           (fun k _=>by simp[cj,F8,EJ])
           (fun k hk=>(ih k hk (by omega)).1)]
         rw[Em (fun k=>(m.choose k:ℚ)*(-1:ℚ)^k)]
         simp only[smul_comm (35:ℚ),ME],
       choose_self,Nat.sub_self,pow_zero,one_mul,Nat.cast_one,
       show (-1:ℚ)^m=1 by dsimp[m];rw[pow_mul,neg_one_sq,one_pow],
       mul_one,one_smul] at ho
     have hs:(35:ℚ)•F m=J m (Ka (g (-35*((3^m:ℕ):ℤ)) (1,0,0))
         (Jy (fun k=>g (cj k) (i.z k)) m)):= by
       rw[Bm,show J m (g (-35*((3^m:ℕ):ℤ)) (1,0,0)) =
           -((35:ℚ)•((3:ℚ)^m•A^m)) by
         rw[Bp];simp only[J,Ba,Algebra.smul_def]
         push_cast;simp only[zero_mul,MQ,ML,map_ofNat];ring1]
       exact LJ (by rw[← ho];abel1)
     rw[hs,Bu m 1 _ _ (A4 Cu idx hidx),Int.cast_one,MF]
   have mf:(35:ℚ)•F d=J d (i.z d)→ Bg 35 F i.z d:=
     Bh (Cs (by omega))
   have mq:∀ (den:ℤ) (e:A0),den≠0→(den:ℚ)•F d=j BC e →Hl d 35 den e (i.z
    d)=true→ Bg 35 F i.z d:=
     fun den e h0 hr hc=>mf (Bt d 35 den h0 e _ hr hc)
   have hd27:d=0∨d=1∨d=2∨d=3∨d=4∨d=5∨d=6∨d=7∨d=8 ∨d=9∨d=10∨d=11∨d=12∨d=13∨d=14∨d=15∨d=16∨d=17∨d=18
    ∨
     d=19∨d=20∨d=21∨d=22∨d=23∨d=24∨d=25∨d=26:= by omega
   rcases hd27 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
   · exact mf (by
       rw[CV,show i.z 0=(945,0,0) from rfl]
       simp[J,Ba,Algebra.smul_def,map_ofNat];norm_num)
   · exact mf (by rw[CW,show i.z 1=(0,0,0) from rfl];simp[J,Ba])
   · exact mf (by
       rw[Cf,show i.z 2=(-1260,0,0) from rfl]
       simp[J,Ba,Algebra.smul_def,map_ofNat,map_neg];ring1)
   · exact mf (by rw[Cg,show i.z 3=(0,0,0) from rfl];simp[J,Ba])
   · exact mq 1 AR (by norm_num) D8 rfl
   · exact mf (by
       rw[Ci,show i.z 5=(32760,204120,0) from rfl]
       simp[J,Ba,Algebra.smul_def,map_ofNat];ring1)
   · exact mf (by
       rw[Cj,show i.z 6=(132300,1224720,0) from rfl]
       simp[J,Ba,Algebra.smul_def,map_ofNat];ring1)
   · exact mq 1 AS (by norm_num) D9 rfl
   · exact mf (by
       rw[Cl,show i.z 8=(-5081580,-40007520,0) from rfl]
       simp[J,Ba,Algebra.smul_def,map_ofNat,map_neg];ring1)
   · exact mf (by
       rw[Cm,show i.z 9=(-23866920,-205752960,347208120) from rfl]
       simp[J,Ba,Algebra.smul_def,map_ofNat,map_neg];ring1)
   · exact mq 1 AI (by norm_num) Cz rfl
   · exact mq 1 AJ (by norm_num) D0 rfl
   · exact mf (by
       rw[CZ,show i.z 12=(-10854432540,-93319989840,223701231600) from rfl]
       simp[J,Ba,Algebra.smul_def,map_ofNat,map_neg];ring1)
   · exact mq 5 AK (by norm_num) D1 rfl
   · exact mq 45 AL (by norm_num) D2 rfl
   · exact mq 2 AM (by norm_num) D3 rfl
   · exact mf (hev 0 (by omega) rfl)
   · exact mq 45 AN (by norm_num) D4 Co
   · exact mq 450 AO (by norm_num) D5 Cp
   · exact mq 10 AP (by norm_num) D6 Cq
   · exact mf (hev 2 (by omega) rfl)
   · exact mq 900 AQ (by norm_num) D7 Cr
   · exact mf (hev 3 (by omega) rfl)
   · exact⟨Cx 0 (by omega) ih,fun h=>False.elim (h.1 rfl)⟩
   · exact mf (hev 4 (by omega) rfl)
   · exact⟨Cx 1 (by omega) ih,fun h=>False.elim (h.2 rfl)⟩
   · exact mf (hev 5 (by omega) rfl)
private def By (N : ℕ) (P E : ℕ → ℤ × ℤ × ℤ) : Bool:=
 W N fun m=>let k:=m+1
  Km (Jy (fun j=>g (Mc j) (Bc k (P (j+1)) (E (k-1-j)))) k)
   (g (8259300*35*(k:ℤ)) (E k))
private theorem EK (L : List D) (N : ℕ) (hN : N ≤ 27) (P E : ℕ → ℤ × ℤ × ℤ) (hp :
 ∀ k ≤ N, Bg 35 (ID L) P k) (hdP : ∀ k < 28, Kh k (P k)) (hdE : ∀ k < 28, Kh k
 (E k)) (h0 : E 0 = (45885, 0, 0)) (hnw : By N P E = true) (k : ℕ) (hk : k ≤ N) : Bg
 45885 (o L) E k:=by
 induction k using Nat.strong_induction_on with
 | h k ih =>
   rcases k with _ | m
   · exact Bh (hdE 0 (by omega)) (by rw[h0];simp[o,J,Ba])
   · set k:=m+1
     have hstep:∀ eps:ℕ,k+eps≤27→(k=23∨k=25→ eps=1) →(∀ x y,Bc (k+eps) x y=Bc k x y) →
      A^eps*((45885:ℚ)•o L k)=J (k+eps) (E k):=
       fun eps heps hbd hmeq=>by
         let fj (j:ℕ):ℤ×ℤ×ℤ:=
           g (Mc j) (Bc k (P (j+1)) (E (k-1-j)))
         have h1:=LS (fun z=>A^eps*((8259300*35*45885:ℚ)•z))
           (F3 L k (by omega))
         rw[Finset.smul_sum,EI,V rfl fun j hj=>show A^eps*((8259300*35*45885:ℚ) •
          ((-1:D)^j*(ID L (j+1)*o L (k-1-j)))) =
             J (k+eps) (fj j) by
             have hjk:j<k:=LL.1 hj
             have hs:(-1:D)^j=algebraMap ℚ D (Mc j:ℚ):= by
               rw[← EJ j,map_pow,map_neg,map_one]
             have hpm:=EV (a:=j+1) (b:=k-1-j) (m:=k+eps)
               (by omega) heps (hp (j+1) (by omega)) (ih (k-1-j) (by omega) (by omega))
               (hdP _ (by omega)) (hdE _ (by omega)) (by omega)
               (fun hb ha=>by have :=hbd (by rcases ha with h | h<;>omega);omega)
             rw[show k+eps-(j+1)-(k-1-j)=eps by omega,hmeq] at hpm
             rw[hs,← Algebra.smul_def,smul_comm _ (Mc j:ℚ),show (8259300*35*45885:ℚ)•(ID L
              (j+1)*o L (k-1-j)) =(8259300:ℚ)•(((35:ℚ)•ID L (j+1)) *
                   ((45885:ℚ)•o L (k-1-j))) by
                 simp only[smul_mul_smul_comm,MC];norm_num,
               mul_smul_comm,mul_smul_comm,hpm,← Bp],
           show (∑ j∈range k,J (k+eps) (fj j)) =J (k+eps) (Jy fj k) from
            (K0 (k+eps) fj k).symm,
           (Kn _ _).mp (A4 hnw m (by omega)),Bp] at h1
         refine Dy (by positivity:(8259300*35*(k:ℚ))≠0) ?_
         rw[← show ((8259300*35*(k:ℤ):ℤ):ℚ)=8259300*35*(k:ℚ) by push_cast;ring1,
           ← h1,← EM]
         simp only[← ME,MC]
         exact LS (fun q:ℚ=>A^eps*(q•_)) (by push_cast;ring1)
     by_cases hbad:k=23∨k=25
     · refine⟨?_,fun h=>False.elim (hbad.elim h.1 h.2)⟩
       simpa using hstep 1 (by rcases hbad with h | h<;>omega) (fun _=>rfl) fun x y=>by
         have b1:ble 23 (k+1)=true:=
           LF.2 (by rcases hbad with h | h<;>omega)
         have b2:ble 23 k=true:=LF.2 (by rcases hbad with h | h<;>omega)
         simp only[Bc,Bj,b1,b2,↓reduceIte]
     · exact Bh (hdE k (by omega)) (by
         simpa using hstep 0 (by omega) (fun h=>False.elim (hbad h)) fun _ _=>rfl)
section
open U (b l)
private def B6 : U (ℤ × ℤ × ℤ) := b (b (b (b (b (l (45885, 0, 0)) (l
 (-136934201831301,-1182519957189312,2904533889426540))) (b (l (329133105,1739408580,0)) (l
 (14572470771495,0,0)))) (b (b (l (6194475,0,0)) (l (-322921370967417,-2481931640214594,0)))
 (b (l (886100569767,7604480230704,-18066701717820)) (l (0,0,0))))) (b (b (b (l (825930,0,
 0)) (l (-21253406705051094,-184798603978764048,479122365430007460))) (b (l (551556054,
 -963364752,65027120760)) (l (66424296473010,0,0)))) (b (b (l (-6607440,-267601320,0)) (l
 (13657814026001730,104690845463509170,0))) (b (l (13351586612112,116378261980344,
 -308456147325060)) (l (0,0,0)))))) (b (b (b (b (l (0,0,0)) (l (2409801872286060,
 20963638539572400,-54564224516155620))) (b (l (-3476614680,-29971347840,50576649480)) (l
 (25620460929504,0,0)))) (b (b (l (8589672,53520264,0)) (l (2135027689844814,16360795066472478,
 0))) (b (l (417855496716,3717142895592,-11477286814140)) (l (0,0,0))))) (b (b (b (l (0,0,
 0)) (l (-161667722993454,-1241215472068758,0))) (b (l (10551090564,101795542128,-552730526460))
 (l (106722365303568,0,0)))) (b (b (l (90191556,561962772,0)) (l (4210976483784,0,0))) (b (l
 (32837321966652,286220270561904,-756124522343820)) (l (0,0,0))))))
end
private theorem B7 : By 26 i.z B6.z = true := rfl
private def CS : ℤ × ℤ × ℤ:=Jy (fun j=>g (Mc j) (Bc 27 (i.z (j+1))
 (B6.z (26-j)))) 26
private theorem CT : Km (Ka (g (8259300 * 35 * 27) (B6.z 27)) (g (-1)
 CS)) (g (8259300 * 45885) (i.z 27)) = true := rfl
private theorem E3 : Hl 27 45885 1620 AH (B6.z 27) = true := rfl
private theorem CU : (35 : ℚ) • F 27 = J 27 (i.z 27):=by
 have hpowL:ID (ofFn BT)=F:=funext fun j=>by
  unfold ID F;rw[List.map_ofFn,List.sum_ofFn];rfl
 have hdE:∀ k<28,Kh k (B6.z k):=fun k hk=>
  Ki B6.z rfl hk
 have hel:∀ k≤26,Bg 45885 (o (ofFn BT)) B6.z k:=
  EK (ofFn BT) 26 (by omega) i.z B6.z
   (hpowL.symm ▸ Cv) (fun _=>Cs) hdE rfl B7
 have hel27:(45885:ℚ)•o (ofFn BT) 27=J 27 (B6.z 27):=
  Bt 27 45885 1620 (by norm_num) AH (B6.z 27) E4 E3
 have hnw:=LS ((8259300*35*45885:ℚ)• ·)
  (F3 (ofFn BT) 27 (by omega))
 rw[M6,MH,M8] at hnw;obtain ⟨s0,hs0⟩:∃ u:ℤ×ℤ×ℤ,u=CS:=⟨_,rfl⟩
 have hck:Km (Ka (g (8259300*35*27) (B6.z 27)) (g (-1) s0))
  (g (8259300*45885) (i.z 27))=true:= by rw[hs0];exact CT
 have hsc:(∑ j∈range 26,(8259300*35*45885:ℚ) •((-1:D)^j*(ID (ofFn BT) (j+1)*o
  (ofFn BT) (26-j)))) =
  J 27 s0:= by
  refine(V rfl fun j hj=> ?_).trans
   (by rw[hs0];exact(K0 27 _ 26).symm)
  have hjk:j<26:=LL.1 hj
  have hs:(-1:D)^j=algebraMap ℚ D (Mc j:ℚ):= by
   rw[← EJ j,map_pow,map_neg,map_one]
  have hpm:=EV (a:=j+1) (b:=26-j) (m:=27) (by omega) le_rfl
   (Cv _ (by omega)) (hel _ (by omega)) (Cs (by omega)) (hdE _ (by omega))
   (by omega) (by omega)
  simp only[show 27-(j+1)-(26-j)=0 by omega,MV,ML] at hpm
  rw[congrFun hpowL (j+1),hs,← Algebra.smul_def,smul_comm _ (Mc j:ℚ),show
   (8259300*35*45885:ℚ)•(F (j+1)*o (ofFn BT) (26-j)) =(8259300:ℚ)•(((35:ℚ)•F (j+1))
   *
     ((45885:ℚ)•o (ofFn BT) (26-j))) by
    simp only[smul_mul_smul_comm,MC];norm_num,
   hpm,← Bp]
 have htop:(8259300*35*45885:ℚ) •((-1:D)^26*(ID (ofFn BT) 27*o (ofFn BT)
  0)) =
  (8259300*45885:ℚ)•((35:ℚ)•F 27):= by
  rw[congrFun hpowL 27,show (-1:D)^26=1 by norm_num,ML,
   show o (ofFn BT) 0=1 from rfl,MK,MC];norm_num
 have hlhs:(8259300*35*45885:ℚ)•(((27:ℕ):D)*o (ofFn BT) 27) =
  J 27 (g (8259300*35*27) (B6.z 27)):= by
  rw[Bp,← hel27,← EM,MC,MC];norm_num
 have hfin :∀ (X:D) (s el q:ℤ×ℤ×ℤ),Km (Ka (g (8259300*35*27) el) (g (-1) s))
  (g (8259300*45885) q)=true →J 27 (g (8259300*35*27) el)=J 27
  s+(8259300*45885:ℚ)•X →
  X=J 27 q:=fun X s el q hc he=>
  Dy (by norm_num:(8259300*45885:ℚ)≠0) (by
   have hz:=LS (J 27) ((Kn _ _).mp hc)
   rw[Bm,Bp 27 (-1),Bp 27 (8259300*45885),Int.cast_neg,Int.cast_one,EL,MF,
    he] at hz
   rw[add_comm (J 27 s),add_neg_cancel_right] at hz
   simpa only[Int.cast_mul,Int.cast_ofNat] using hz)
 exact hfin _ s0 (B6.z 27) (i.z 27) hck (by rw[← hlhs,hnw,hsc,htop])
private theorem Cn (d : ℕ) (hd : d ≤ 27) : Bg 35 F i.z d:=by
 rcases eq_or_lt_of_le hd with rfl | h
 · exact Bh (Cs (by omega)) CU
 · exact Cv d (by omega)
private theorem CD : W 28 (fun d => Km (Bj d (Jy (fun k => g
 ((f d k : ℤ) * ((2 ^ (d - k) : ℕ) : ℤ)) (i.z k)) (d + 1))) (g (275310 * ((3 ^ d
 : ℕ) : ℤ)) (CC.z d))) = true := rfl
private theorem CH (d : ℕ) (hd : d ≤ 27) : Bg 35 CA CC.z d:=by
 have hbp:=CD;let cj (k:ℕ):ℤ:=(f d k:ℤ)*((2^(d-k):ℕ):ℤ)
 have hrd:=Bu d ((3^d:ℕ):ℤ)
  (Jy (fun k=>g (cj k) (i.z k)) (d+1)) (CC.z d)
  (A4 hbp d (by omega))
 have hlo:=Ed le_rfl hd cj (fun k=>(d.choose k:ℚ)*(2:ℚ)^(d-k))
  (fun k _=>by simp[cj,F8]) fun k hk=>(Cn k (by omega)).1
 have hcd:J d (Jy (fun k=>g (cj k) (i.z k)) (d+1)) =
  J d (Jy (fun k=>g (cj k) (i.z k)) d) +
   J d (i.z d):= by
  rw[K0,M6,← K0]
  rw[Bp,show (cj d:ℚ)=1 by
   simp[cj,show f d d=1 by rw[F8,choose_self]],one_smul]
 have hsum:(35:ℚ)•(((3:ℚ)^d)•CA d) =
  J d (Jy (fun k=>g (cj k) (i.z k)) d)+(35:ℚ)•F d:= by
  rw[CG d,M6,MH,choose_self,Nat.sub_self,MV,MV,ML,Nat.cast_one,MK,MF,←
   hlo,M8]
  exact LS (· +_) (V rfl fun k _=>by rw[smul_comm,ME])
 have h30:((3:ℚ)^d)≠0:=pow_ne_zero d (by norm_num)
 by_cases hbad:d=23∨d=25
 · refine⟨Dy h30 ?_,fun h=>False.elim (hbad.elim h.1 h.2)⟩
   have hp:=LS (A* ·) hsum
   rw[smul_comm (35:ℚ),mul_smul_comm,mul_add,(Cn d hd).1,show J (d+1) (i.z
    d)=A*J d (i.z d) from
     (Bs d _ _ _ (Cs (by omega)).1 (Cs (by omega)).2).symm,
    show A*J d (Jy (fun k=>g (cj k) (i.z k)) d) +
     A*J d (i.z d)=A*J d (Jy (fun k=>
      g (cj k) (i.z k)) (d+1)) by rw[hcd,MN],
    hrd,mul_smul_comm,show (((3^d:ℕ):ℤ):ℚ)=(3:ℚ)^d by push_cast;rfl] at hp
   rw[← mul_smul_comm (35:ℚ),mul_smul_comm ((3:ℚ)^d)] at hp
   exact hp.trans (LS (((3:ℚ)^d)• ·)
    (Bs d (CC.z d).1 _ _ (CE (by omega)).1 (CE (by omega)).2))
 · refine Bh (CE (by omega)) (Dy h30 ?_)
   rw[smul_comm,hsum,(Cn d hd).2 ⟨fun h=>hbad (Or.inl h),fun h=>hbad (Or.inr h)⟩,
    ← hcd,hrd];push_cast;rfl
private theorem An : By 27 CC.z Ak = true := rfl
private theorem Am (k : ℕ) (hk : k ≤ 27) (hne : k ≠ 23 ∧ k ≠ 25) : (45885 : ℚ) • Ag k = Ba k
 (Ah.z k) (Ai.z k) (Aj.z k) :=
 (EK Db 27 le_rfl CC.z Ak CH (fun _ => CE) (fun _ =>
  Al) rfl An k hk).2 hne
private theorem BN (k : ℕ) (hk : k ≤ 27) : A * ((45885 : ℚ) • Ag k) = Ba (k + 1)
 (Ah.z k) (Ai.z k) (Aj.z k) :=
 (EK Db 27 le_rfl CC.z Ak CH (fun _ => CE) (fun _ =>
  Al) rfl An k hk).1
private theorem E1 (L : List (Dual ℚ (Fin 7 → ℚ))) : ∀ (m : ℕ) (w :
 I.weylGroup →₀ ℚ) (l : ℕ), (∀ u ∈ w.support, weylLength Z u = l) → ∀ u ∈ ((o
 (L.map C2) m).1 w).support, m ≤ l ∧ weylLength Z u + m = l:=by
 induction L with
 | nil => intro m w l hw u hu;cases m with
   | zero => exact⟨Nat.zero_le l,by simpa using hw u hu⟩
   | succ _ =>
     change u∈(0:I.weylGroup→₀ℚ).support at hu;simp at hu
 | cons χ χs ih =>
   intro m w l hw u hu
   classical
   cases m with
   | zero => exact⟨Nat.zero_le l,by simpa using hw u hu⟩
   | succ m =>
     simp only[List.map_cons,o] at hu
     rcases mem_union.mp (Finsupp.support_add hu) with h1 | h2
     · exact ih (m+1) w l hw u h1
     · change u∈(KD Z χ ((o (χs.map C2) m).1 w)).support at h2
       rcases mem_biUnion.mp (Finsupp.support_sum h2) with ⟨v,hv,huv⟩
       rcases ih m w l hw v hv with ⟨hml,hvl⟩
       dsimp only[LinearMap.smulRight_apply,LinearMap.id_apply] at huv
       rcases mem_biUnion.mp (Finsupp.support_finsetSum (Finsupp.support_smul huv))
         with ⟨i,hi,hui⟩
       have hui':=Finsupp.support_smul hui
       have heq:u=v*ofIdx I i:= by
         by_contra hne
         exact(Finsupp.mem_support_iff.1 hui') (Finsupp.single_eq_of_ne' (Ne.symm hne))
       have hc:weylLength Z v=weylLength Z u+1:= by
         rw[heq];exact((LK.1 hi).2.2).symm
       exact⟨by omega,by omega⟩
end E7Cohomology
section
open Finset
section
open Finset Finsupp
private theorem MW {α : Type} (t : Finset α) (f : α → D) (x) : (∑ a ∈ t, f a).1 x = ∑ a ∈ t,
 (f a).1 x := Dl t f x
private theorem Ma {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ∑ i : Fin n, f i.1 = ∑ i ∈
 range n, f i := sum_univ_eq_sum_range f n
private theorem zA {a b} (h : (a && b) = true) : a = true ∧ b = true :=
 LG.1 h
private theorem zN {n f} (h : W n f = true) (k) (hk : k < n) : f k = true :=
 A4 h k hk
private theorem zE {a b} (h : LV a b = true) : a = b := (LW a b).mp h
private theorem zL {a b} (h : ble a b = true) : a ≤ b := LF.1 h
private theorem zQ {a b} (h : beq a b = true) : a = b := Nat.beq_eq.mp h
private theorem L6 {f g : ℕ → ℤ} (h : (W 7 fun c => LV (f c) (g c)) = true) : T f =
 T g := Az fun s => by
 simp only[y];exact_mod_cast zE (zN h s.1 s.2)
private def H : (I.weylGroup →₀ ℚ) →ₗ[ℚ] I.weylGroup →₀ ℚ :=
 I9 Z BS
private def Y (χ : Dual ℚ (Fin 7 → ℚ)) : End ℚ
 (I.weylGroup →₀ ℚ) := KD Z χ
private def B (k : Fin 56) : I.weylGroup →₀ ℚ:=single (Dm k) (1:ℚ)
private def Mo : List (Fin 7) → I.weylGroup
 | [] => 1
 | s :: ss=>DQ s*Mo ss
private theorem Nr (K : List (Fin 7)) (s : Fin 7) : Mo (K ++ [s]) = Mo K * DQ s:=by
 induction K with | nil=>simp[Mo] | cons _ _ ih=>simp[Mo,ih,MI]
private theorem NS (u : I.weylGroup) (j : Z.support) (hp : Z.IsPos
 (u.1.indexEquiv j.1)) : single (u * ofIdx I j.1) (1 : ℚ) = IJ Z j
 (single u 1):=by unfold IJ;rw[M5,MF,LM hp]
private theorem NU (u : I.weylGroup) (s : Fin 7) (hp : Z.IsPos (u.1.indexEquiv
 (G s))) : single (u * DQ s) (1 : ℚ) = IJ Z (Da s) (single u 1) :=
 NS u (Da s) hp
private theorem Mp (c : ℚ) (χ : Dual ℚ (Fin 7 → ℚ)) : Y (c • χ) = c • Y χ :=
 map_smul (KE Z) c χ
private theorem Nb {u v : I.weylGroup} (hv : v ∈ (single u (1 : ℚ)).support) :
 v = u := by by_contra h; exact mem_support_iff.1 hv (single_eq_of_ne' (Ne.symm h))
private theorem Ns (χ : Dual ℚ (Fin 7 → ℚ)) {m : ℕ} (hm : 1 ≤ m) : (Y χ ^ m) (single (1 :
 I.weylGroup) 1) = 0 :=
 KH Z χ fun u hu => by
  rw[Nb hu,show weylLength Z (1:I.weylGroup)=0 from
   (Du 0).2.1];omega
private theorem NW (a t : Fin 7) (u : I.weylGroup) (he : u.1.indexEquiv (G
 t) = G a) : u = DQ a * (u * DQ t):=by
 have h:=EC u (G t);rw[he] at h
 dsimp only[DQ];rw[h,← MI,KP,ML]
private theorem Np (K : List (Fin 7)) (t : Fin 7) (hn : ¬Z.IsPos ((Mo K).1.indexEquiv
 (G t))) : ∃ i < K.length, Mo (K.eraseIdx i) = Mo K * DQ t:=by
 induction K with
 | nil => exact absurd (Hy Z (Da t)) hn
 | cons a as ih =>
  by_cases h:Z.IsPos ((Mo as).1.indexEquiv (G t))
  · refine⟨0,by simp,NW a t (Mo as) ?_⟩
    by_contra hne;exact hn (II Z (Da a) h hne)
  · rcases ih h with ⟨i,hl,he⟩
    exact⟨i+1,by simp[hl],by simp[List.eraseIdx_cons_succ,Mo,he,MI]⟩
private theorem No (S : Finset (Fin 7)) : ∀ (n : ℕ) (K : List (Fin 7)), K.length ≤ n → (∀ s ∈ K,
 s ∈ S) → ∀ (m : ℕ) (χ₁ χ₂ : Dual ℚ (Fin 7 → ℚ)), (∀ s ∈ S, χ₁ (I.coroot
 (G s)) = χ₂ (I.coroot (G s))) → (Y χ₁ ^ m) (single (Mo K) 1) =
 (Y χ₂ ^ m) (single (Mo K) 1)
 | 0, K, hK, _, m, χ₁, χ₂, _ =>
  by
  rw [List.eq_nil_of_length_eq_zero (show K.length = 0 by omega)]
  rcases m with _ | m; · rfl
  change (Y χ₁ ^ (m + 1)) (single 1 1) = (Y χ₂ ^ (m + 1)) (single 1 1)
  rw [Ns χ₁ (by omega), Ns χ₂ (by omega)]
 | n + 1, K, hKn, hKS, m, χ₁, χ₂, hχ =>
  by
  rcases K.eq_nil_or_concat with rfl | ⟨K', s, rfl⟩
  · exact No S n [] (by simp) (by simp) m χ₁ χ₂ hχ
  simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hKn hKS ⊢
  have hs : s ∈ S := hKS s (by simp)
  have hK' : ∀ a ∈ K', a ∈ S := fun a ha => hKS a (List.mem_append_left _ ha); rw [Nr]
  by_cases hp : Z.IsPos ((Mo K').1.indexEquiv (G s))
  · have hr : ∀ t ∈ S,
      IF I (G s) χ₁ (I.coroot (G t)) =
      IF I (G s) χ₂ (I.coroot (G t)) :=
     fun t ht => by simp [IF, hχ t ht, hχ s hs]
    rw [NU _ s hp]; dsimp only [Y]; rw [KI, KI]
    refine LU (· + ·) (LS _ (No S n K' (by omega) hK' m _ _ hr)) ?_
    rw [show χ₁ (I.coroot (Da s).1) = χ₂ (I.coroot (Da s).1) from
     hχ s hs]
    refine LS _ (V rfl fun j _ => ?_)
    have h1 := No S n K' (by omega) hK' (m - 1 - j) _ _ hr
    have c1 := LinearMap.congr_fun (KG Z χ₁ (IF I
     (G s) χ₂) j (m - 1 - j)) (single (Mo K') 1)
    have c2 := LinearMap.congr_fun (KG Z χ₂ (IF I
     (G s) χ₂) j (m - 1 - j)) (single (Mo K') 1)
    simp only [M3] at c1 c2; dsimp only [Y] at h1
    exact (LS _ h1).trans (c1.trans
     ((LS _ (No S n K' (by omega) hK' j χ₁ χ₂ hχ)).trans c2.symm))
  · rcases Np K' s hp with ⟨i, _, he⟩
    have hl := List.length_eraseIdx_le K' i; rw [← he]
    exact No S n _ (by omega) (fun a ha => hK' a (List.mem_of_mem_eraseIdx ha)) m χ₁ χ₂ hχ
private theorem NT (i : Fin 126) (ψ : Dual ℚ (Fin 7 → ℚ)) : IF I i
 (IF I i ψ) = ψ := LinearMap.ext fun y => by
 change (ψ y-ψ _*_)-(ψ _-ψ _*I.pairing i i)*_=ψ y;rw[I.pairing_same];ring
private theorem Na {t : ℕ} (s : Z.support) (f : Fin t → Dual ℚ (Fin 7 → ℚ)) (σ :
 Perm (Fin t)) (ε : Fin t → ℚ) (m : ℕ) (hε : ∀ a, ε a ^ 2 = 1 ∧ ε a ^ m = 1) (hσ : ∀ a,
 IF I s.1 (f a) = ε a • f (σ a)) (x : I.weylGroup →₀ ℚ) : ∑ a : Fin
 t, (Y (f a) ^ m) (IJ Z s x) = IJ Z s (∑ a : Fin t, (Y (f a) ^ m)
 x):=by
 have hwc:∀ (c:ℚ) χ,KD Z (c•χ)=c•KD Z χ:=Mp;dsimp only[Y]
 simp_rw[KI,M7,← map_sum]
 have h1:∑ a,(KD Z (IF I s.1 (f a))^m) x =
  ∑ a,(KD Z (f a)^m) x:= by
  simp_rw[hσ,hwc,smul_pow,(hε _).2,one_smul]
  exact Equiv.sum_comp σ fun a=>(KD Z (f a)^m) x
 rw[h1];suffices h2:(∑ a:Fin t,f a (I.coroot s.1)•∑ j∈range m,
  (KD Z (f a)^j)
   ((KD Z (IF I s.1 (f a))^(m-1-j)) x))=0 by
  rw[h2,MQ]
 set T:=∑ a:Fin t,f a (I.coroot s.1)•∑ j∈range m,(KD Z (f a)^j) ((KD
  Z (IF I s.1 (f a))^(m-1-j)) x)
 have hn:T= -T:= by
  refine(Equiv.sum_comp σ fun a=>f a (I.coroot s.1)•∑ j∈range m,(KD Z (f
   a)^j) ((KD Z (IF I s.1 (f a))^(m-1-j)) x)).symm.trans ?_
  rw[← Finset.sum_neg_distrib];refine V rfl fun a _=> ?_
  let g:=IF I s.1 (f a)
  have hfs:f (σ a)=ε a•g:= by
   dsimp only[g];rw[hσ a,MC,← sq,(hε a).1,MF]
  have hgs:IF I s.1 (f (σ a))=ε a•f a:= by
   rw[hfs,show IF I s.1 (ε a•g)=ε a•IF I s.1 g from
    LinearMap.ext fun y=>by simp[IF];ring,NT]
  have hcs:f (σ a) (I.coroot s.1)= -(ε a*f a (I.coroot s.1)):= by
   rw[hfs,LN,MD];change ε a*(f a _-f a _*I.pairing s.1 s.1)=_
   rw[I.pairing_same];ring
  rw[hcs,neg_smul];refine LS (-·) ?_
  rw[← sum_range_reflect,M8,M8];refine V rfl fun j hj=> ?_
  have hlt:=LL.1 hj
  rw[show m-1-(m-1-j)=j by omega,hgs,hfs,hwc,hwc,smul_pow,smul_pow,
   LN,LN,map_smul,smul_smul,smul_smul,
   show ε a*f a (I.coroot s.1)*ε a^(m-1-j)*ε a^j =
    ε a^m*f a (I.coroot s.1) by
    have :ε a*ε a^(m-1-j)*ε a^j=ε a^m:= by
     rw[MI,← MU,← MT,show m-1-j+j+1=m by omega]
    rw[← this];ring,
   (hε a).2,one_mul]
  exact LS (f a (I.coroot s.1)• ·)
   (LinearMap.congr_fun (KG Z (f a) g j (m-1-j)) x).symm
 exact(smul_eq_zero.mp (show (2:ℚ)•T=0 by
  rw[two_smul];exact(LS (· +T) hn).trans (neg_add_cancel T))).resolve_left (by norm_num)
private theorem NQ (S : Finset (Fin 7)) {t : ℕ} (f : Fin t → Dual ℚ (Fin 7 → ℚ)) {m : ℕ}
 (hm : 1 ≤ m) (hinv : ∀ s ∈ S, ∃ (σ : Perm (Fin t)) (ε : Fin t → ℚ), (∀ a, ε a ^ 2 = 1 ∧ ε a
 ^ m = 1) ∧ ∀ a, IF I (G s) (f a) = ε a • f (σ a)) (K : List (Fin 7))
 (hK : ∀ s ∈ K, s ∈ S) : ∑ a : Fin t, (Y (f a) ^ m) (single (Mo K) 1) = 0:=by
 suffices ∀ n (L:List (Fin 7)),L.length≤n→(∀ s∈L,s∈S) →∑ a:Fin t,(Y (f a)^m) (single (Mo L) 1)=0
  from this K.length K le_rfl hK
 intro n;induction n with
 | zero => intro L hL _;rw[List.eq_nil_of_length_eq_zero (show L.length=0 by omega)]
           exact sum_eq_zero fun a _=>Ns (f a) hm
 | succ n ih =>
  intro L hLn hLS;rcases L.eq_nil_or_concat with rfl | ⟨L',s,rfl⟩
  · exact ih [] (by simp) (by simp)
  simp only[List.concat_eq_append,List.length_append,List.length_singleton] at hLn hLS ⊢
  have hL':∀ c∈L',c∈S:=fun c hc=>hLS c (List.mem_append_left _ hc)
  rw[Nr];by_cases hp:Z.IsPos ((Mo L').1.indexEquiv (G s))
  · rcases hinv s (hLS s (by simp)) with ⟨σ,ε,hε,hσ⟩
    rw[NU _ s hp,Na (Da s) f σ ε m hε hσ,ih L' (by omega) hL',map_zero]
  · rcases Np L' s hp with ⟨i,_,he⟩;have hl:=List.length_eraseIdx_le L' i;rw[← he]
    exact ih _ (by omega) fun c hc=>hL' c (List.mem_of_mem_eraseIdx hc)
private theorem Lw (m : ℕ) (z : I.weylGroup →₀ ℚ) : (CA m).1 z = ∑ a : Fin 27, (Y
 (I.root' (Aq a)) ^ m) z :=
 (LS (fun u : D => u.1 z) (CF m)).trans (MW univ (fun a : Fin 27 => C2
  (I.root' (Aq a)) ^ m) z)
private theorem M0 {u : I.weylGroup} (h : A1 Z BS u) : H (single u 1) =
 single u 1:=by unfold H I9;rw[M5,MF,LM h]
private theorem Lz {u : I.weylGroup} (h : ¬A1 Z BS u) : H (single u 1) =
 0:=by unfold H I9;rw[M5,MF,LO h]
private theorem Lu (m : ℕ) (x : I.weylGroup →₀ ℚ) : H ((CA m).1 x) = H ((CA m).1
 (H x)):=by
 refine induction_linear x (by simp) (fun a b ha hb=>by simp[map_add,ha,hb]) fun u c=> ?_
 rw[show single u c=c•single u (1:ℚ) by simp];simp only[M9];congr 1
 by_cases hm:A1 Z BS u
 · rw[M0 hm]
 rw[Lz hm,map_zero,map_zero,Lw];unfold A1 at hm;push Not at hm;rcases hm with ⟨j,hj,hnj⟩
 set v:=u*ofIdx I j.1
 have hvp:Z.IsPos (v.1.indexEquiv j.1):= by
  change Z.IsPos (u.1.indexEquiv (I.reflectionPerm j.1 j.1))
  rw[show I.reflectionPerm j.1 j.1=I6 I j.1 from
   I.root.injective (by
    rw[← I.reflectionPerm_root,I.root_coroot_two,IL]
    ext;simp;ring),KX]
  exact(I8 Z _).mp hnj
 have huv:single u (1:ℚ)=IJ Z j (single v 1):= by
  rw[← NS v j hvp];dsimp only[v];rw[MI,KP,MK]
 have hfn:∀ a:Fin 27,∃ c:Fin 27,IF I j.1 (I.root' (Aq a)) =
   I.root' (Aq c):=fun a=>by
  have h:IF I j.1 (I.root' (Aq a)) ∈As.map
   I.root':=(Ax j hj).subset
   (List.mem_map_of_mem (List.mem_map_of_mem (by simp[As])))
  simp only[As,List.mem_map,List.mem_finRange,true_and] at h
  rcases h with ⟨_,⟨c,rfl⟩,hc⟩;exact⟨c,hc.symm⟩
 choose σ hσ using hfn
 have hi:Injective σ:=fun a c hac=>by
  have he:=LS (IF I j.1) ((hσ a).trans ((LS (I.root' ∘ Aq)
   hac).trans (hσ c).symm))
  rw[NT,NT] at he;refine Ar (I.root.injective ?_)
  rw[← Ac (I.root (Aq a)),← Ac (I.root
   (Aq c))]
  exact LS Ab he
 rw[huv,Na j _ (ofBijective σ (Finite.injective_iff_bijective.mp hi))
  (fun _=>1) m (fun _=>⟨one_pow 2,one_pow m⟩) (fun a=>by simp[hσ a])]
 exact IA Z hj _
private theorem M1 (x : I.weylGroup →₀ ℚ) : H (E.1 x) = H (E.1 (H x)):=by
 change H ((24:ℚ)⁻¹•(CA 5).1 x)=H ((24:ℚ)⁻¹•(CA 5).1 (H x));rw[M9,M9,Lu]
private theorem M2 (x : I.weylGroup →₀ ℚ) : H (S.1 x) = H (S.1 (H x)):=by
 change H ((504:ℚ)⁻¹•(CA 9).1 x)=H ((504:ℚ)⁻¹•(CA 9).1 (H x));rw[M9,M9,Lu]
private theorem Lv (m : ℕ) (x : I.weylGroup →₀ ℚ) : H ((Y Bz ^ m) x) = H ((Y
 Bz ^ m) (H x)):=by
 have ho:∀ j∈BS,Bz (I.coroot j.1)=0:=fun j hj=>by
  rcases mem_map.mp j.2 with ⟨s,_,hs⟩;change G s=j.1 at hs
  have hne:s.1≠6:=fun e=>
   Finset.ne_of_mem_erase hj (LD (hs.symm.trans (LS G (LB e))))
  rw[← hs,C1,y,I1 hne];simp
 induction m with
 | zero =>
  change H x=H (H x)
  refine induction_linear x (by simp)
   (fun a b ha hb=>by rw[MB,MB,← ha,← hb]) fun u c=> ?_
  rw[show single u c=c•single u (1:ℚ) by simp,M9,M9];congr 1
  by_cases h:A1 Z BS u<;>simp[M0,Lz,h]
 | succ m ih =>
  simp only[MT,M3];dsimp only[H,Y] at ih ⊢
  rw[IC Z BS Bz ho,ih,← IC Z BS Bz ho]
private def L1 (x : I.weylGroup →₀ ℚ) : Ideal D where
 carrier a := a.1 x = 0
 add_mem' {a b} ha hb := by change a.1 x + b.1 x = 0; rw [ha, hb, MQ]
 zero_mem' := rfl
 smul_mem' c _ ha := by change c.1 _ = 0; rw [ha, map_zero]
private def Lm (x : I.weylGroup →₀ ℚ) : D →ₐ[ℚ] D ⧸ L1 x:=
 Ideal.Quotient.mkₐ ℚ (L1 x)
private theorem Ll {x : I.weylGroup →₀ ℚ} {a b : D} : Lm x a = Lm x b ↔ a.1 x =
 b.1 x :=
 Ideal.Quotient.eq.trans sub_eq_zero
private theorem Nq (χ : Dual ℚ (Fin 7 → ℚ)) (m d : ℕ) {z : I.weylGroup →₀ ℚ}
 (hz : ∀ u ∈ z.support, weylLength Z u = d) : ∀ u ∈ ((Y χ ^ m) z).support, m ≤ d ∧ weylLength
 Z u + m = d := fun u hu => by
 have he:o ((List.replicate m χ).map C2) m=C2 χ^m:= by
  simpa using F5 ((List.replicate m χ).map C2)
 exact E1 (List.replicate m χ) m z d hz u (by rw[he];exact hu)
private theorem NR (m d : ℕ) {z : I.weylGroup →₀ ℚ} (hz : ∀ u ∈ z.support, weylLength
 Z u = d) : ∀ u ∈ ((CA m).1 z).support, m ≤ d ∧ weylLength Z u + m = d := fun u hu => by
 classical
 rw[Lw] at hu;rcases mem_biUnion.mp (support_finsetSum hu) with ⟨a,_,ha⟩;exact Nq _ m d hz u ha
private theorem Nu (k : Fin 56) : ∀ u ∈ (B k).support, weylLength Z u = Dn k.1 :=
 fun u hu => by
 rw[Nb hu];exact(Du k).2.1
private theorem Lp : H (B 0) = B 0 := M0 fun j _ => Hy Z j
private theorem NG {z : I.weylGroup →₀ ℚ} (hz : ∀ u ∈ z.support, weylLength Z u
 = 0) : z = z 1 • B 0 ∧ H z = z:=by
 have h1:z=z 1•B 0:= by
  ext u;by_cases hu:u=1
  · subst hu;change _=_*(single (1:I.weylGroup) (1:ℚ)) 1;simp
  · change _=_*(single (1:I.weylGroup) (1:ℚ)) u
    rw[single_eq_of_ne' (Ne.symm hu),MM]
    by_contra hc;exact hu (E2 (hz u (mem_support_iff.2 hc)))
 exact⟨h1,by rw[h1,M9,Lp]⟩
private theorem Nt {a b : ℚ} (h : a • B 0 = b • B 0) : a = b:=by
 simpa[B] using LI h (Dm 0)
private def Lf : ℤ → U ℤ
 | .ofNat 0 => .l 0 | .ofNat (n + 1) => .l (.ofNat (n + 1))
 | .negSucc 0 => .l (.negSucc 0) | .negSucc (n+1)=>.l (.negSucc (n+1))
private def L4 : U ℤ → U ℤ → U ℤ
 | .l x, .l y => .b (.l x) (.l y) | .l x, .b c d => .b (.l x) (.b c d)
 | .b a b,.l y => .b (.b a b) (.l y) | .b a b,.b c d=>.b (.b a b) (.b c d)
private def Mh (f : ℕ → ℤ) : ℕ → ℕ → ℕ → U ℤ
 | 0, o, _ => Lf (f o)
 | d+1,o,st => L4 (Mh f d o (2*st)) (Mh f d (o+st) (2*st))
private theorem Mv (f : ℕ → ℤ) : ∀ d o st k, k < 2 ^ d → (Mh f d o st).z k = f (o + k * st)
 | 0, o, _, 0, _ =>
  by
  simp only [Mh, Nat.zero_mul, MQ];rcases f o with (_ | _) | (_ | _) <;> rfl
 | d + 1, o, st, k, hk =>
  by
  have hb : ∀ a b, L4 a b = .b a b := fun a b => by cases a <;> cases b <;> rfl
  unfold Mh; rw [hb]; unfold U.z
  have hk2 : k / 2 < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
  rcases LP k with h | h
  · simp only [h, show beq 0 1 = false from rfl, cond_false, Mv f d _ _ _ hk2]
    rw [← MI, show k / 2 * 2 = k by omega]
  · simp only [h, show beq 1 1 = true from rfl, cond_true, Mv f d _ _ _ hk2]
    rw [show o + st + k / 2 * (2 * st) = o + (k / 2 * 2 + 1) * st by ring,
     show k / 2 * 2 + 1 = k by omega]
private def Mg (f : ℕ → ℤ) : U ℤ := Mh f 6 0 1
private theorem Nd (f : ℕ → ℤ) {k : ℕ} (hk : k < 64) : (Mg f).z k = f k:=by
 unfold Mg;simpa using Mv f 6 0 1 k hk
private def LZ (t : U ℤ) (k : ℕ) : ℤ:=
 match BO.z k with
 | [] => 0 | [a]=>t.z a | [a,b]=>t.z a+t.z b
 | [a,b,c] => t.z a+t.z b+t.z c | L=>(L.map t.z).sum
private def Lb : U ℤ → U ℤ
 | .l v => Mg (LZ (.l v)) | .b a b => Mg (LZ (.b a b))
private theorem NB (m : ℕ) (t : U ℤ) (g : ℕ → ℤ) (h : ∀ k < 56, t.z k = g k) : ∀ k < 56,
 (Lb^[m] t).z k = BQ^[m] g k:=by
 have hp:W 56 (fun k=>(BO.z k).all fun j=>ble (j+1) 56)=true:=rfl
 induction m with
 | zero => exact h
 | succ m ih =>
  intro k hk;simp only[iterate_succ_apply']
  rw[show ∀ s,Lb s=Mg (LZ s) from fun s=>by cases s<;>rfl,Nd _ (by omega),
   show LZ _ k=((BO.z k).map (Lb^[m] t).z).sum by
    unfold LZ;rcases BO.z k with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | _⟩⟩⟩<;>simp[MO],
   BR _ k hk,BP,← List.sum_eq_foldl]
  exact LS List.sum (List.map_congr_left fun j hj=>
   ih j (zL (List.all_eq_true.mp (zN hp k hk) j hj)))
private def La (ks : List (ℕ × ℤ)) : U ℤ → Bool
 | .l _ => false
 | .b x y => (W 56 fun m=>(ks.any fun p=>
  beq m p.1) || LV ((U.b x y).z m) 0) &&
  ks.all fun p=>LV ((U.b x y).z p.1) p.2
private theorem N6 (v : ℕ → ℤ) (t : U ℤ) (ht : ∀ j < 56, t.z j = v j) (ks : List (Fin 56 × ℤ))
 (hnd : (ks.map Prod.fst).Nodup) (hok : La (ks.map fun p => (p.1.1, p.2)) t = true) : B9 v =
 (ks.map fun p => (p.2 : ℚ) • B p.1).sum:=by
 classical
 cases t with | l _=>cases hok | b x y=>
 rcases zA hok with ⟨h0,hv⟩
 have hsub:B9 v=∑ k∈(ks.map Prod.fst).toFinset,((U.b x y).z k.1:ℚ)•B k:= by
  unfold B9 B8
  refine(V rfl fun j _=>by dsimp only;rw[ht j.1 j.2];rfl).trans
   (sum_subset (subset_univ _) fun j _ hj=> ?_).symm
  have ha:=zN h0 j.1 j.2
  have hf:((ks.map fun p=>(p.1.1,p.2)).any fun p=>beq j.1 p.1)=false:=
   LH.2 fun he=>by
    rcases List.any_eq_true.mp he with ⟨_,hm,hb⟩;rcases List.mem_map.mp hm with ⟨p,hp,rfl⟩
    exact hj (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,LB (zQ hb).symm⟩))
  rw[hf,Bool.false_or,LW] at ha;change ((U.b x y).z j.1:ℚ)•_=0;simp[ha]
 rw[hsub,List.sum_toFinset _ hnd,List.map_map];refine LS List.sum (List.map_congr_left ?_)
 intro p hp;have hq:=List.all_eq_true.mp hv (p.1.1,p.2) (List.mem_map_of_mem hp)
 change ((U.b x y).z p.1.1:ℚ)•B p.1=_;rw[zE hq]
private theorem NA (m : ℕ) (v : ℕ → ℤ) (ks : List (Fin 56 × ℤ)) (hnd : (ks.map Prod.fst).Nodup)
 (hok : La (ks.map fun p => (p.1.1, p.2)) (Lb^[m] (Mg v)) = true) : H ((Y Bz ^ m) (B9
 v)) = (ks.map fun p => (p.2 : ℚ) • B p.1).sum:=by
 rw[show H ((Y Bz^m) (B9 v))=B9 (BQ^[m] v) from E7 m v]
 exact N6 _ _ (NB m _ v fun j hj=>Nd v (by omega)) ks hnd hok
private def Mb (k n : ℕ) : ℤ := if beq n k then 1 else 0
private theorem NY (k : Fin 56) : B k = B9 (Mb k.1):=by
 unfold B9 B8 Mb
 rw[sum_eq_single k (fun j _ hj=>by simp[I1 fun e=>hj (LB e)])
  (fun h=>absurd (mem_univ k) h)];simp[B]
private theorem NC (m : ℕ) (k : Fin 56) (ks : List (Fin 56 × ℤ)) (hnd : (ks.map Prod.fst).Nodup)
 (hok : La (ks.map fun p => (p.1.1, p.2)) (Lb^[m] (Mg (Mb k.1))) = true) : H ((Y Bz ^ m)
 (B k)) = (ks.map fun p => (p.2 : ℚ) • B p.1).sum:=by rw[NY k];exact NA m _ ks hnd hok
private def Mr : ℕ → ℕ → ℤ
 | 0, 0 => 1 | 1, 0 => -1 | 1, 1 => 1 | 2, 1 => -1 | 2, 2 => 1
 | 3,2 =>  -1 | 3,3=>1 | 4,3=> -1 | 4,4=>1 | 5,4=> -1 | _,_=>0
private def e (br : ℕ) (w : ℕ → ℤ) (s : ℕ) : ℤ:=
 if beq s 6 then w 0 else if beq s 5 then w 1 else if beq s 4 then w 2
 else if beq s 3 then w 3 else if beq s br then w 4 else 0
private def Kz (br a s : ℕ) : ℤ := if beq s (3 - br) then (if ble 4 a then 1 else 0)
 else if beq s 0&&beq br 2 then (if beq a 5 then 1 else 0) else e br (Mr a) s
private def L2 (i a : ℕ) : ℕ := if beq a i then i + 1 else if beq a (i + 1) then i else a
private def Lo (b i : ℕ) : ℕ := if beq i 4 then b else 6 - i
private theorem N2 (b : ℕ) (h : b = 1 ∨ b = 2) : (W 5 fun i => W 6 fun a => ble
 (L2 i a + 1) 6 && beq (L2 i (L2 i a)) a && LV (Kz b a (Lo b i)) (e b (Mr a) (Lo b
 i)) && W 7 fun c => LV (Kz b a c - Kz b a (Lo b i) * Ap (Lo b i) c)
    (Kz b (L2 i a) c)) = true := by rcases h with rfl | rfl <;> rfl
private theorem Mw {br s : Fin 7} (hs : s ∈ ({6, 5, 4, 3, br} : Finset (Fin 7))) : ∃ i : Fin 5,
 s.1 = Lo br.1 i.1:=by
 simp only[mem_insert,mem_singleton] at hs;rcases hs with rfl | rfl | rfl | rfl | rfl
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact⟨2,rfl⟩
 · exact⟨3,rfl⟩
 · exact⟨4,rfl⟩
private def Ld (sw : ℕ → ℕ) (h : ∀ a : Fin 6, (ble (sw a.1 + 1) 6 && beq (sw (sw a.1))
 a.1) = true) : Perm (Fin 6) :=
 let f : Fin 6 → Fin 6 := fun a => ⟨sw a.1, zL (zA (h a)).1⟩
 have hl:Function.LeftInverse f f:=fun a=>LB (zQ (zA (h a)).2)
 ⟨f,f,hl,hl⟩
private theorem My (br : Fin 7) (hbr : br = 1 ∨ br = 2) (K : List (Fin 7)) (hK : ∀ s ∈ K, s ∈
 ({6, 5, 4, 3, br} : Finset (Fin 7))) {k : ℕ} (hk : 1 ≤ k) : (∑ i : Fin 5, C2 (T (e br.1
 (Mr i.succ.1))) ^ k).1 (single (Mo K) 1) = (-(C2 (T (e br.1 (Mr 0))) ^ k)).1 (single
 (Mo K) 1):=by
 let f:Fin 6→Dual ℚ (Fin 7→ℚ):=fun a=>T (Kz br.1 a.1)
 have hbb:=N2 br.1 (by rcases hbr with rfl | rfl<;>simp)
 have hinv:∀ s∈({6,5,4,3,br}:Finset (Fin 7)),∃ (σ:Perm (Fin 6)) (ε:Fin 6→ℚ),(∀ a,ε a^2=1∧ε
  a^k=1) ∧
  ∀ a,IF I (G s) (f a)=ε a•f (σ a):=fun s hs=>by
  rcases Mw hs with ⟨i,hsi⟩;have ha:=fun a:Fin 6=>zN (zN hbb i.1 i.2) a.1 a.2
  refine⟨Ld (L2 i.1) fun a=>(zA (zA (ha a)).1).1,fun _=>1,fun _=>⟨one_pow 2,one_pow k⟩,fun
   a=>Az ?_⟩
  intro c;rw[MF];dsimp only[f];rw[B0,y,y,hsi]
  exact LS (Int.cast (R:=ℚ)) (zE (zN (zA (ha a)).2 c.1 c.2))
 have hfz:∀ a:Fin 6,(Y (f a)^k) (single (Mo K) 1) =
  (C2 (T (e br.1 (Mr a.1)))^k).1 (single (Mo K) 1):=fun a=>
  No _ K.length K le_rfl hK k _ _ fun s hs=>by
   rcases Mw hs with ⟨i,hi⟩;dsimp only[f];rw[y,y,hi]
   exact_mod_cast zE (zA (zA (zN (zN hbb i.1 i.2) a.1 a.2)).1).2
 have hv:=NQ _ f hk hinv K hK
 rw[sum_univ_succ,hfz 0,V rfl fun i _=>hfz i.succ] at hv
 rw[MW];exact eq_neg_of_add_eq_zero_right hv
private theorem Mx {R : Type*} [CommRing R] [Algebra ℚ R] (h : R) (z : Fin 5 → R) (hp : ∀ k, 1 ≤
 k → k ≤ 5 → ∑ i : Fin 5, z i ^ k = -h ^ k) : (∑ i, (h - z i) ^ 5 = 6 * h ^ 5) ∧ (∑ i, (h + z i) ^
 5 = -26 * h ^ 5) ∧ (∑ i : Fin 5, ∑ j : Fin 5, (if i.1 < j.1 then (-z i - z j) ^ 5 else 0) = -26 *
 h ^ 5) ∧ (∑ i : Fin 5, ∑ j : Fin 5, (if i.1 < j.1 then (h + z i + z j) ^ 5 else 0) = 66 * h ^ 5) ∧
 (∑ i, (-z i) ^ 5 = h ^ 5):=by
 have p1:∑ i,z i= -h:= by simpa using hp 1 le_rfl (by omega)
 have p2:=hp 2 (by omega) (by omega);have p3:=hp 3 (by omega) (by omega)
 have p4:=hp 4 (by omega) (by omega);have p5:=hp 5 (by omega) le_rfl
 let q (a b:R):=5*a^5-5*a^4*b*h-10*a^3*b^2*h^2 -
  10*a^2*b^3*h^3-5*a*b^4*h^4-b^5*h^5
 have sg:∀ a b:R,∑ i,(a+b*z i)^5=q a b:=fun a b=>by
  simp_rw[show ∀ i,(a+b*z i)^5=a^5+5*a^4*b*z i +10*a^3*b^2*z i^2+10*a^2*b^3*z i^3+5*a*b^4*z i^4 +
   b^5*z i^5 from fun _=>by ring,M7,sum_const,card_fin,nsmul_eq_mul,
   ← Finset.mul_sum,p1,p2,p3,p4,p5];dsimp only[q];norm_num;ring
 have pr:∀ a b c:R,(∑ i,q (a+b*z i) b)-q a (2*b)=2*c*h^5 →
  ∑ i:Fin 5,∑ j:Fin 5,(if i.1<j.1 then (a+b*z i+b*z j)^5 else 0) =
   c*h^5:=fun a b c hc=>by
  have h2:(2:R)*∑ i:Fin 5,∑ j:Fin 5,
   (if i.1<j.1 then (a+b*z i+b*z j)^5 else 0)=2*c*h^5:= by
   rw[← hc,← sg a (2*b),← V rfl fun i _=>sg (a+b*z i) b]
   simp only[Fin.sum_univ_five,Fin.isValue];norm_num;ring
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show (2:ℚ)•(_-c*h^5)=0 by
   rw[Algebra.smul_def,map_ofNat];linear_combination h2)).resolve_left (by norm_num))
 refine⟨by simpa[MS] using (sg h (-1)).trans (by ring),
  by simpa using (sg h 1).trans (by ring),
  by simpa[MS] using pr 0 (-1) (-26) (by
     simp_rw[show ∀ i,q (0+ -1*z i) (-1)=h^5+5*h^4*z i+10*h^3*z i^2 +
      10*h^2*z i^3+5*h*z i^4+ -5*z i^5 from fun _=>by dsimp[q];ring,
      sum_add_distrib,sum_const,card_fin,nsmul_eq_mul,← Finset.mul_sum,p1,p2,p3,p4,p5]
     dsimp[q];norm_num;ring),
  by simpa using pr h 1 66 (by
     simp_rw[show ∀ i,q (h+1*z i) 1= -26*h^5+ -50*h^4*z i+ -20*h^3*z i^2 +
      20*h^2*z i^3+20*h*z i^4+5*z i^5 from fun _=>by dsimp[q];ring,
      sum_add_distrib,sum_const,card_fin,nsmul_eq_mul,← Finset.mul_sum,p1,p2,p3,p4,p5]
     dsimp[q];norm_num;ring),
  by simpa using (sg 0 (-1)).trans (by ring)⟩
private def Lc (k : ℕ) : ℕ := 594092617 / 8 ^ k % 8
private def Le (k : ℕ) : ℕ := 764820250 / 8 ^ k % 8
private def Ky (b m : ℕ) : ℤ × ℤ × ℤ × ℕ × ℕ:=
 if m<5 then (1,-1,0,m+1,0) else if m<10 then (1,1,0,m-4,0)
 else if beq b 1 then
  if m<15 then (1,1,0,m-9,0)
  else if m<25 then (0,-1,-1,Lc (m-15)-1+1,Le (m-15)-1+1)
  else (0,0,0,0,0)
 else if m<20 then (1,1,1,Lc (m-10)-1+1,Le (m-10)-1+1)
 else if m<25 then (0,-1,0,m-19,0) else if m<26 then (1,0,0,0,0) else (0,0,0,0,0)
private def L0 (b m t : ℕ) : ℤ:=
 let c:=Ky b m;c.1*Mr 0 t+c.2.1*Mr c.2.2.2.1 t+c.2.2.1*Mr c.2.2.2.2 t
private def Lt (pk : ℕ) : Bool := W 27 fun m => ble ((pk >>> (5 * m)) % 32 + 1) 27 &&
 W 27 fun n=>!(beq ((pk >>> (5*m))%32) ((pk >>> (5*n))%32)) || beq m n
private def Ly (pk : ℕ) (h : Lt pk = true) : Perm (Fin 27) :=
 let g : Fin 27 → Fin 27 := fun m => ⟨(pk >>> (5 * m.1)) % 32, zL (zA (zN h m.1 m.2)).1⟩
 ofBijective g (Finite.injective_iff_bijective.mp fun m n he => LB (by
  have hv : (pk >>> (5 * m.1)) % 32 = (pk >>> (5 * n.1)) % 32 := LS Fin.val he
  simpa [hv] using zN (zA (zN h m.1 m.2)).2 n.1 n.2))
private theorem NZ {A : Type*} [AddCommMonoid A] (g : ℕ → A) (a b : ℕ) : ∑ k ∈ range (a + b), g k
 = (∑ k ∈ range a, g k) + ∑ k ∈ range b, g (k + a):=by
 induction b with
 | zero => simp
 | succ b ih => rw[← Nat.add_assoc,M6,ih,M6,MO,Nat.add_comm a]
private theorem N7 (m : ℕ) (k : Fin 56) (p : ℤ) (hk : La [(0, p)] (Lb^[m] (Mg (Mb k.1))) =
 true) :
 H ((Y Bz ^ m) (B k)) = (p : ℚ) • B 0 := by simpa using NC m k [(0, p)] (by simp) hk
private theorem Mu (br : Fin 7) (hbr : br = 1 ∨ br = 2) (k : Fin 56) (hw : Dm k = Mo [br, 3,
 4, 5, 6]) (hl : Dn k.1 = 5) (md : ℕ → ℕ → ℤ) (pk : ℕ)
  (hp1 : Lt pk = true) (hp2 : (W 27 fun m => W 5 fun i => let s := Lo br.1 i
   LV (DU s (L (Au.z m))) (e br.1 (md ((pk >>> (5 * m)) % 32)) s)) = true)
  (hh : La [(0, 1)] (Lb^[5] (Mg (Mb k.1))) = true) (tot : ℤ)
  (hev : (let φ (w : ℕ → ℤ) := Lm (B k) (C2 (T (e br.1 w)))
   (∀ r, 1 ≤ r → r ≤ 5 → ∑ i : Fin 5, φ (Mr i.succ.1) ^ r = -φ (Mr 0) ^ r) →
   ∑ m : Fin 27, φ (md m.1) ^ 5 = (tot : ℚ) • φ (Mr 0) ^ 5)) :
  E.1 (B k) = ((tot : ℚ) / 24) • B 0:=by
 let S:Finset (Fin 7):={6,5,4,3,br}
 have hK:∀ s∈([br,3,4,5,6]:List (Fin 7)),s∈S:= by
  simp only[S,List.mem_cons,List.not_mem_nil,or_false,mem_insert,mem_singleton]
  rintro s (rfl | rfl | rfl | rfl | rfl)<;>simp
 let σ:=Ly pk hp1
 have hcg:∀ m:Fin 27,(Y (I.root' (Aq m))^5) (B k) =
   (Y (T (e br.1 (md (σ m).1)))^5) (B k):=fun m=>by
  dsimp only[B];rw[hw];refine No S 5 _ le_rfl hK 5 _ _ fun s hs=> ?_
  rw[show I.root' (Aq m)=_ from DO ⟨Au.z m.1,Av
   m.1 m.2⟩,y,y]
  rcases Mw hs with ⟨i,hi⟩;rw[hi];exact_mod_cast zE (zN (zN hp2 m.1 m.2) i.1 i.2)
 have hzp:∀ r,1≤r→ r≤5 →∑ i:Fin 5,Lm (B k) (C2 (T (e br.1 (Mr i.succ.1))))^r =
    -Lm (B k) (C2 (T (e br.1 (Mr 0))))^r:=fun r hr _=>by
  simp only[← map_pow,← MA,← map_neg];refine Ll.mpr ?_
  dsimp only[B];rw[hw];exact My br hbr _ hK hr
 have hq:=hev hzp;simp only[← map_pow,← MA,← M9] at hq
 have hz0:(Y (T (e br.1 (Mr 0)))^5) (B k)=B 0:= by
  have he:(Y (T (e br.1 (Mr 0)))^5) (B k)=(Y Bz^5) (B k):= by
   dsimp only[B];rw[hw];refine No S 5 _ le_rfl hK 5 _ _ fun s _=> ?_
   rw[C1];rcases hbr with rfl | rfl
   · rw[Fin.val_one,L6 (f:=e 1 (Mr 0)) (g:=fun c=>if c.beq 6 then 1 else 0) rfl]
   · rw[Fin.val_two,L6 (f:=e 2 (Mr 0)) (g:=fun c=>if c.beq 6 then 1 else 0) rfl]
  have hl0:∀ u∈((Y Bz^5) (B k)).support,weylLength Z u=0:=fun u hu=>by
   have :=(Nq Bz 5 5 (hl ▸ Nu k) u hu).2;omega
  rw[he,← (NG hl0).2];simpa using N7 5 k 1 hh
 have ho:∀ (n:ℕ) χ,(C2 χ^n).1 (B k)=(Y χ^n) (B k):=fun n χ=>by
  induction n with
  | zero => rfl
  | succ n ih => rw[MT,MT,M3,← ih];rfl
 have hs:=(MW univ (fun n:Fin 27=>C2 (T (e br.1 (md n.1)))^5) (B k)).trans (V rfl fun
  n _=>ho 5 _)
 have ht:((tot:ℚ)•C2 (T (e br.1 (Mr 0)))^5).1 (B k)=(tot:ℚ)•B 0:=
  LS ((tot:ℚ)• ·) ((ho 5 _).trans hz0)
 unfold E;change (24:ℚ)⁻¹•(CA 5).1 (B k)=_
 rw[Lw,V rfl fun m _=>hcg m,
  Equiv.sum_comp σ fun n=>(Y (T (e br.1 (md n.1)))^5) (B k),← hs,Ll.mp hq,ht,
  MC,div_eq_inv_mul]
private def Lq : ℕ := 36485633586542663331806183320862946592800
private def Lr : ℕ := 36441727039703851098336901775912352188448
private def L3 (b k : ℕ) (md : ℕ → ℕ → ℤ) (pk : ℕ) : Bool:=Lt pk&&(W 27 fun m=>W 5 fun
 i=>LV (DU (Lo b i) (L (Au.z m))) (e b (md ((pk >>> (5*m))%32)) (Lo b
 i)))&&La [(0,1)] (Lb^[5] (Mg (Mb k)))
private theorem Mz : L3 1 5 (L0 1) Lq = true := rfl
private theorem N1 : L3 2 6 (L0 2) Lr = true := rfl
private theorem Nk : E.1 (B 5) = (-3 : ℚ) • B 0 ∧ E.1 (B 6) = (2 : ℚ) • B 0:=by
 have h10:∀ {Q:Type} [CommRing Q] (F:ℕ→ℕ→Q),(∑ r:Fin 10,F (Lc r.1-1) (Le r.1-1)) =
  ∑ i:Fin 5,∑ j:Fin 5,if i.1<j.1 then F i.1 j.1 else 0:=fun F=>by
  simp only[sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ,MR]
  norm_num[Lc,Le];ring
 have cf:∀ b m p q r u v,Ky b m=(p,q,r,u,v)→∀ x,Lm x (C2 (T (e b (L0 b
  m))))^5=((p:ℤ)*Lm x (C2 (T (e b (Mr 0)))) +(q:ℤ)*Lm x (C2 (T (e b (Mr u))))
  +
   (r:ℤ)*Lm x (C2 (T (e b (Mr v)))))^5:=fun b m p q r u v hc x=>by
  have hd:T (e b (L0 b m))=(p:ℚ)•T (e b (Mr 0)) +
   (q:ℚ)•T (e b (Mr u))+(r:ℚ)•T (e b (Mr v)):= by
   rw[← B1,← B1,← B1,← Ay,← Ay]
   exact LS T (funext fun s=>by unfold e L0;rw[hc];split_ifs<;>simp)
  rw[hd];simp only[MB,M9];simp only[Algebra.smul_def,map_intCast]
 have s5:∀ {Q:Type} [AddCommMonoid Q] (g:ℕ→Q),∑ m:Fin 27,g m.1 =(∑ i:Fin 5,g i.1)+(∑ i:Fin 5,g
  (i.1+5))+(∑ r∈range 15,g (r+10)) +
   g 25+g 26:=fun g=>by
  rw[Ma,show 27=25+2 from rfl,NZ g 25 2,show 25=10+15 from rfl,NZ g 10 15,show 10=5+5 from
   rfl,NZ g 5 5,
   ← Ma g 5,← Ma (fun i=>g (i+5)) 5,
   sum_range_succ (n:=1),sum_range_one]
  simp[MO]
 refine⟨(Mu 1 (Or.inl rfl) 5 rfl rfl (L0 1) Lq (zA (zA Mz).1).1
  (zA (zA Mz).1).2 (zA Mz).2 (-72) fun hzp=>by
   dsimp only[Fin.val_one] at hzp ⊢;rcases Mx _ _ hzp with ⟨r1,r2,r3,_,_⟩
   let g m:=Lm (B 5) (C2 (T (e 1 (L0 1 m))))^5
   rw[s5 g,show 15=5+10 from rfl,NZ _ 5 10,← Ma,← Ma,
    Fintype.sum_congr (fun i:Fin 5=>g i.1) _ fun i=>
     cf 1 i.1 1 (-1) 0 i.succ.1 0 (by simp[Ky,i.2]) (B 5),
    Fintype.sum_congr (fun i:Fin 5=>g (i.1+5)) _ fun i=>cf 1 (i.1+5) 1 1 0 i.succ.1 0
     (by rw[Ky,LO (by omega),LM (by omega)];simp) (B 5),
    Fintype.sum_congr (fun i:Fin 5=>g (i.1+10)) _ fun i=>cf 1 (i.1+10) 1 1 0 i.succ.1 0
     (by rw[Ky,LO (by omega),LO (by omega),LM (by simp),LM (by omega)];simp) (B 5),
    (V rfl fun r _=>by dsimp only[g];rw[cf 1 (r.1+5+10) 0 (-1) (-1)
      (Lc r.1-1+1) (Le r.1-1+1)
                         (by rw[Ky,LO (by omega),LO (by omega),LM (by simp),LO (by omega),
                          LM (by omega)];simp)];simp[MS]).trans (h10 fun a b=>
                         (-Lm (B 5) (C2 (T (e 1 (Mr (a+1))))) - Lm (B 5) (C2
                          (T (e 1 (Mr (b+1))))))^5)]
   dsimp only[g];rw[cf 1 25 0 0 0 0 0 rfl,cf 1 26 0 0 0 0 0 rfl]
   simp only[Int.cast_one,Int.cast_neg,Int.cast_zero,Int.cast_ofNat,ML,neg_mul,zero_mul,MQ,← MS,
     Algebra.smul_def,
    map_neg,map_ofNat]
   simp only[Fin.val_succ] at r3;rw[r1,r2,r3];ring).trans (by norm_num),
  (Mu 2 (Or.inr rfl) 6 rfl rfl (L0 2) Lr (zA (zA N1).1).1
   (zA (zA N1).1).2 (zA N1).2 48 fun hzp=>by
   dsimp only[Fin.val_two] at hzp ⊢;rcases Mx _ _ hzp with ⟨r1,r2,_,r4,r5⟩
   let g m:=Lm (B 6) (C2 (T (e 2 (L0 2 m))))^5
   rw[s5 g,show 15=10+5 from rfl,NZ _ 10 5,← Ma,← Ma,
    Fintype.sum_congr (fun i:Fin 5=>g i.1) _ fun i=>
     cf 2 i.1 1 (-1) 0 i.succ.1 0 (by simp[Ky,i.2]) (B 6),
    Fintype.sum_congr (fun i:Fin 5=>g (i.1+5)) _ fun i=>cf 2 (i.1+5) 1 1 0 i.succ.1 0
     (by rw[Ky,LO (by omega),LM (by omega)];simp) (B 6),
    (V rfl fun r _=>by dsimp only[g];rw[cf 2 (r.1+10) 1 1 1
      (Lc r.1-1+1) (Le r.1-1+1)
                         (by rw[Ky,LO (by omega),LO (by omega),LO (by simp),
                          LM (by omega)];simp)];simp[MO]).trans (h10 fun a b=>
                         (Lm (B 6) (C2 (T (e 2 (Mr 0)))) +Lm (B 6) (C2 (T (e
                          2 (Mr (a+1))))) +Lm (B 6) (C2 (T (e 2 (Mr (b+1))))))^5),
    Fintype.sum_congr (fun i:Fin 5=>g (i.1+10+10)) _ fun i=>
     cf 2 (i.1+10+10) 0 (-1) 0 i.succ.1 0 (by
     rw[Ky,LO (by omega),LO (by omega),LO (by simp),LO (by omega),
      LM (by omega)];simp) (B 6)]
   dsimp only[g];rw[cf 2 25 1 0 0 0 0 rfl,cf 2 26 0 0 0 0 0 rfl]
   simp only[Int.cast_one,Int.cast_neg,Int.cast_zero,Int.cast_ofNat,ML,neg_mul,zero_mul,MQ,← MS,
     zero_sub,
    Algebra.smul_def,map_ofNat]
   simp only[Fin.val_succ] at r4;rw[r1,r2,r4,r5];ring).trans (by norm_num)⟩
private theorem Lx (z : I.weylGroup →₀ ℚ) (l : ℕ) (hz : ∀ u ∈ z.support, weylLength
 Z u = l) (ks : List (Fin 56)) (hnd : ks.Nodup) (hb : (W 56 fun n => (ks.any fun k =>
 beq n k.1) || !(beq (Dn n) l)) = true) : H z = (ks.map fun k => z (Dm k) • B
 k).sum:=by
 classical
 have hi:∀ u,A1 Z BS u↔IsMinCosetRep Z v u:=fun u=>
  ⟨fun h j hj=>h j (mem_erase.mpr ⟨hj,mem_univ j⟩),fun h j hj=>h j (Finset.ne_of_mem_erase hj)⟩
 have h1:H z=∑ k:Fin 56,if Dn k.1=l then z (Dm k)•B k else 0:= by
  have h0:H z=∑ u∈z.support,if IsMinCosetRep Z v u then z u•single u 1 else 0:=
   by conv_lhs=>rw[show z=∑ u∈z.support,z u•single u 1 by ext;simp[single_apply]]
      rw[MA];refine V rfl fun u _=> ?_;rw[M9]
      by_cases hm:IsMinCosetRep Z v u
      · rw[M0 ((hi u).mpr hm),LM hm]
      · rw[Lz (mt (hi u).mp hm),LO hm,MG]
  rw[h0];ext w
  simp only[finsetSum_apply,apply_ite (fun f:_→₀ℚ=>f w),Finsupp.zero_apply,Finsupp.coe_smul,
   Pi.smul_apply,MD,B,single_apply,mul_ite,MK,MM]
  by_cases hw:IsMinCosetRep Z v w
  · rcases Ds w hw with ⟨k,rfl⟩
    rw[sum_eq_single k (fun j _ hj=>by
     split_ifs with _ h2;· exact absurd (Dt h2) hj
     · rfl
     · rfl) (fun h=>absurd (mem_univ k) h)]
    by_cases hs:Dm k∈z.support
    · rw[sum_eq_single (Dm k) (fun u _ hu=>by
       by_cases h1:IsMinCosetRep Z v u
       · simp[h1,hu]
       · simp[h1]) (fun h=>absurd hs h),LM hw,
       LM ((Du k).2.1.symm.trans (hz _ hs))]
    · rw[sum_eq_zero fun u hu=>by
       split_ifs with _ h2;· exact absurd (h2 ▸ hu) hs
       · rfl
       · rfl,notMem_support_iff.1 hs];split_ifs<;>rfl
  · rw[sum_eq_zero fun u _=>by
     split_ifs with h1 h2;· exact absurd (h2 ▸ h1) hw
     · rfl
     · rfl,sum_eq_zero fun k _=>by
     split_ifs with _ h2;· exact absurd (h2 ▸ (Du k).1) hw
     · rfl
     · rfl]
 rw[h1,← sum_subset (subset_univ ks.toFinset) fun j _ hj=>by
  have ha:=zN hb j.1 j.2
  have hf:(ks.any fun k=>beq j.1 k.1)=false:=LH.2 fun h=>by
   rcases List.any_eq_true.mp h with ⟨k,hk,he⟩
   exact hj (List.mem_toFinset.mpr (LB (zQ he) ▸ hk))
  rw[hf,Bool.false_or] at ha;exact LO fun e=>by simp[e] at ha,
  List.sum_toFinset _ hnd]
 refine LS List.sum (List.map_congr_left fun k _=> ?_)
 by_cases he:Dn k.1=l
 · exact LM he
 · have hz0:z (Dm k)=0:=notMem_support_iff.1 fun hs=>
    he ((Du k).2.1.symm.trans (hz _ hs))
   rw[LO he,hz0,zero_smul]
private theorem N9 (n : ℕ) (x : I.weylGroup →₀ ℚ) : (Y Bz ^ n) x = (A ^ n).1
 x:=by
 induction n with
 | zero => rfl
 | succ n ih => rw[MT,MT,M3,ih];rfl
private theorem NK (u v : D) (x : I.weylGroup →₀ ℚ) : u.1 (v.1 x) = (u * v).1 x
 := rfl
private theorem NV (q : ℚ) (u : D) (x : I.weylGroup →₀ ℚ) : (q • u).1 x = q •
 u.1 x := rfl
private theorem Kx :
 (let t := Lb^[17] (Mg (Mb 55))
  La [(16, 442), (17, 748), (18, 78)] t && La [(0, 13110)] (Lb^[10] t)) = true := rfl
private theorem NE :
 (let f (k : ℕ) (p q r : ℤ) := let t := Lb^[17] (Mg (Mb k))
  La [(5, p), (6, q)] t && La [(0, r)] (Lb^[5] t)
  f 49 3206 4318 7524 && f 50 2380 3206 5586) = true := rfl
private theorem Nh : H ((A ^ 27).1 (B 55)) = (13110 : ℚ) • B 0 ∧ H ((A ^ 22 * E).1
 (B 55)) = (-1710 : ℚ) • B 0 ∧ H ((A ^ 18 * S).1 (B 55)) = (-78 : ℚ) • B 0 ∧ H ((A ^
 17 * E ^ 2).1 (B 55)) = (220 : ℚ) • B 0 ∧ H ((A ^ 13 * (E * S)).1 (B 55)) = (9 : ℚ)
 • B 0 ∧ H ((A ^ 12 * E ^ 3).1 (B 55)) = (-30 : ℚ) • B 0 ∧ H ((A ^ 8 * (E ^ 2 *
 S)).1 (B 55)) = (-2 : ℚ) • B 0:=by
 have ln:∀ {u1 u2 u3:D} {v1 v2 v3:ℚ},H (u1.1 (B 55))=v1•B 0 →H (u2.1 (B 55))=v2•B 0→H
  (u3.1 (B 55))=v3•B 0→∀ a b c r:ℚ,a*v1+b*v2+c*v3=r →
  H ((a•u1+b•u2+c•u3).1 (B 55))=r•B 0:=fun h1 h2 h3 a b c r hr=>by
  change H (a•_+b•_+c•_)=_
  rw[MB,MB,M9,M9,M9,h1,h2,h3,MC,MC,MC,← add_smul,← add_smul,hr]
 have hh:H ((A^27).1 (B 55))=(13110:ℚ)•B 0:= by
  have hk:=(zA Kx).2;rw[← Function.iterate_add_apply] at hk;rw[← N9];exact N7 27 55 13110 hk
 have hu:H ((A^22*E).1 (B 55))=(-1710:ℚ)•B 0:= by
  have hs:=LS (A^4* ·) Ep
  simp only[MM,MN,ME,← MI,← MU] at hs
  rw[show A^22*E=(-3/23:ℚ)•A^27 from sub_eq_zero.mp ((smul_eq_zero.mp
   (show (23:ℚ)•(A^22*E-(-3/23:ℚ)•A^27)=0 by
    simp_rw[Ek];rw[← hs];module)).resolve_left (by norm_num))]
  change H ((-3/23:ℚ)•(A^27).1 (B 55))=_;rw[M9,hh,MC];norm_num
 have hv:H ((A^18*S).1 (B 55))=(-78:ℚ)•B 0:= by
  have hs:=LS (A^8* ·) En
  simp only[MM,MN,ME,← MI,← MU] at hs
  have he:A^18*S=(59/1330:ℚ)•A^27+(27/70:ℚ)•(A^22*E):=
   sub_eq_zero.mp ((smul_eq_zero.mp (show (-1330:ℚ)•(A^18*S -
    ((59/1330:ℚ)•A^27+(27/70:ℚ)•(A^22*E)))=0 by
     rw[Ek,← hs];module)).resolve_left (by norm_num))
  rw[he];change H (_+_)=_;rw[MB,NV,NV,M9,M9,hh,hu,MC,MC,← add_smul];norm_num
 have u2mul:∀ (n:ℕ) (w:D),A^n*(E^2*w) =
  (-2/3:ℚ)•(A^(n+10)*w)+(-6:ℚ)•(A^(n+5)*(E*w)) +
  (50/3:ℚ)•(A^(n+1)*(S*w)):=fun n w=>by
  rw[Er];simp only[add_mul,MN,smul_mul_assoc,ME]
  exact LU _ (LU _ (LS _ (by ring)) (LS _ (by ring)))
   (LS _ (by ring))
 have hu2:H ((A^17*E^2).1 (B 55))=(220:ℚ)•B 0:= by
  have he:=u2mul 17 (1:D);simp only[MK] at he;rw[he]
  exact ln hh hu hv _ _ _ _ (by norm_num)
 have huv:H ((A^13*(E*S)).1 (B 55))=(9:ℚ)•B 0:= by
  rw[Ef];simp only[MN,ME,← MI,← MU]
  exact ln hh hu hv _ _ _ _ (by norm_num)
 have hu3:H ((A^12*E^3).1 (B 55))=(-30:ℚ)•B 0:= by
  rw[pow_succ E 2,u2mul 12 E,← sq,mul_comm S E]
  exact ln hu hu2 huv _ _ _ _ (by norm_num)
 have hv2:H ((A^9*S^2).1 (B 55))=(0:ℚ)•B 0:= by
  rw[Eg];simp only[MN,ME,← MI,← MU]
  exact ln hh hu hv _ _ _ _ (by norm_num)
 have hu2v:H ((A^8*(E^2*S)).1 (B 55))=(-2:ℚ)•B 0:= by
  rw[u2mul 8 S,← sq];exact ln hv huv hv2 _ _ _ _ (by norm_num)
 exact⟨hh,hu,hv,hu2,huv,hu3,hu2v⟩
private theorem Nw (m : ℕ) (k : Fin 56) (p q : ℤ) (hk : La [(5, p), (6, q)] (Lb^[m] (Mg (Mb
 k.1))) = true) : H (E.1 (H ((Y Bz ^ m) (B k)))) = (p * -3 + q * 2 : ℚ) • B 0:=by
 rw[NC m k [(5,p),(6,q)] (by simp[Fin.ext_iff]) hk]
 simp only[List.map,List.sum_cons,List.sum_nil,MQ,MB,M9,Nk.1,Nk.2,Lp,MC,← add_smul]
private theorem Nj : H (E.1 (B 55)) = (2 : ℚ) • B 49 + (-3 : ℚ) • B 50:=by
 set z:=E.1 (B 55)
 have hp:H z=z (Dm 49)•B 49+z (Dm 50)•B 50:= by
  simpa using Lx z 22 (fun u hu=>by
   have :=(NR 5 27 (Nu 55) u (support_smul hu)).2;omega)
   [49,50] (by simp[Fin.ext_iff]) rfl
 rcases Nh with ⟨_,hu,_,hu2,_,_,_⟩;rcases zA NE with ⟨k49,k50⟩
 rcases zA k49 with ⟨k49a,k49b⟩;rcases zA k50 with ⟨k50a,k50b⟩
 rw[← Function.iterate_add_apply] at k49b k50b;set a:=z (Dm 49);set b:=z (Dm 50)
 have e1:7524*a+5586*b= -1710:= by
  have h:H ((Y Bz^22) z)=(-1710:ℚ)•B 0:= by dsimp only[z];rw[N9,NK];exact hu
  rw[Lv,hp,MB,M9,M9,MB,M9,M9,N7 22 49 7524 k49b,N7 22 50 5586 k50b] at h
  simp only[MC,← add_smul] at h;have :=Nt h;push_cast at this;linarith
 have e2 : -982*a-728*b=220:= by
  have h:H (E.1 ((Y Bz^17) z))=(220:ℚ)•B 0:= by
   dsimp only[z];rw[N9,NK,NK,mul_comm E,MI,← sq];exact hu2
  rw[M1,Lv,hp] at h;simp only[MB,M9,← M1] at h
  rw[M1 ((Y Bz^17) _),M1 ((Y Bz^17) _),Nw 17 49 3206 4318 k49a,Nw 17 50 2380 3206 k50a,
   MC,MC,← add_smul] at h
  have :=Nt h;push_cast at this;linarith
 rw[hp,show a=2 by linarith,show b= -3 by linarith]
private def Md : ℕ → ℕ
 | 1 => 2 | 2 => 1 | 10 => 11 | 11 => 10 | 15 => 16 | 16 => 15
 | 20 => 21 | 21=>20 | 25=>26 | 26=>25 | k=>k
private def Mf (i : ℕ) : ℕ := if i < 63 then Md i else Md (i - 63) + 63
private def zT (s : Fin 7) : Fin 7 := if s = 1 then 2 else if s = 2 then 1 else s
private theorem Ml (s : Fin 7) : (zT s).1 = Md s.1:=by
 rcases s with ⟨v,hv⟩
 rcases (show v=0∨v=1∨v=2∨v=3∨v=4∨v=5∨v=6 by omega) with
  rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>rfl
private theorem Mj (s : Fin 7) : zT (zT s) = s:=by
 by_cases h1:s=1;· subst h1;rfl
 by_cases h2:s=2;· subst h2;rfl
 simp[zT,h1,h2]
private theorem Mk {s : Fin 7} (hs : s ≠ 0) : zT s ≠ 0 := fun e => hs (by rw [← Mj s, e]; rfl)
private theorem Nc {a c : Fin 7} (ha : a ≠ 0) (hc : c ≠ 0) : Ao (zT a) (zT c) = Ao a
 c:=by
 have hb:(W 6 fun a=>W 6 fun c=>
  LV (Ap (Md (a+1)) (Md (c+1))) (Ap (a+1) (c+1)))=true:=rfl
 have ha0:a.1≠0:=fun e=>ha (LB e);have hc0:c.1≠0:=fun e=>hc (LB e)
 have h:=(LW _ _).mp
  (zN (zN hb (a.1-1) (by omega)) (c.1-1) (by omega))
 rw[show a.1-1+1=a.1 by omega,show c.1-1+1=c.1 by omega,← Ml,← Ml] at h;exact h
private theorem NX (a : Fin 7) (j : Fin 126) : ((DQ a).1.indexEquiv j).1 = DT a.1 j.1 :=
 LS Fin.val (show I.reflectionPerm (G a) j = DR a j from
  I.root.injective ((DN (G a) j).trans (DS a
  j).symm))
private theorem Nf : (W 6 fun a => LV (d (a + 1) 0) 0 && W 126 fun j => !(LV
 (d j 0) 0) || (beq (DT (Md (a + 1)) (Mf j)) (Mf (DT (a + 1) j)) && LV
 (d (DT (a + 1) j) 0) 0)) = true := rfl
private theorem Ng (K : List (Fin 7)) (hK : ∀ s ∈ K, s ≠ 0) (t : Fin 7) (ht : t ≠ 0) :
 Z.IsPos ((Mo (K.map zT)).1.indexEquiv (G (zT t))) ↔ Z.IsPos ((Mo
 K).1.indexEquiv (G t)):=by
 have h0:(W 126 fun j=>A7 (ble (Mf j+1) 63) (ble (j+1) 63))=true:=rfl
 have hr:∀ M:List (Fin 7),(∀ s∈M,s≠0) →((Mo (M.map zT)).1.indexEquiv (G (zT t))).1 =Mf
  ((Mo M).1.indexEquiv (G t)).1 ∧
   d ((Mo M).1.indexEquiv (G t)).1 0=0:=fun M=>by
  induction M with
  | nil =>
   intro _;have ht0:t.1≠0:=fun e=>ht (LB e)
   have h2:=zE (zA (zN Nf (t.1-1) (by omega))).1;rw[show t.1-1+1=t.1 by omega] at h2
   exact⟨by change (zT t).1=Mf t.1;rw[Mf,LM (by omega),Ml],h2⟩
  | cons s ss ih =>
   intro hM;have hs0:s.1≠0:=fun e=>hM s List.mem_cons_self (LB e)
   rcases ih fun c hc=>hM c (List.mem_cons_of_mem s hc) with ⟨ie,iz⟩
   set j:=(Mo ss).1.indexEquiv (G t)
   have hc:=zN (zA (zN Nf (s.1-1) (by omega))).2 j.1 j.2
   simp only[iz,LX,Bool.not_true,Bool.false_or,show s.1-1+1=s.1 by omega,
    LG,Nat.beq_eq,LW] at hc
   change ((DQ (zT s)).1.indexEquiv _).1=Mf ((DQ s).1.indexEquiv j).1 ∧d ((DQ
    s).1.indexEquiv j).1 0=0
   rwa [NX,NX,ie,Ml]
 rw[EB,EB,(hr K hK).1,Nat.lt_iff_add_one_le,Nat.lt_iff_add_one_le,← LF,←
  LF,A8 (zN h0 _ ((Mo K).1.indexEquiv (G t)).2)]
private def L5 : List (Dual ℚ (Fin 7 → ℚ)) → (I.weylGroup →₀ ℚ) →
 I.weylGroup →₀ ℚ
 | [], x => x | χ :: L, x => Y χ (L5 L x)
private def L7 (s : Fin 7) : List (Dual ℚ (Fin 7 → ℚ)) → List (ℚ × List
 (Dual ℚ (Fin 7 → ℚ)))
 | [] => []
 | χ :: L=>(χ (I.coroot (G s)),
   L.map (IF I (G s))) :: (L7 s L).map fun p=>(p.1,χ :: p.2)
private def Mi (a b : Dual ℚ (Fin 7 → ℚ)) : Prop := ∀ c : Fin 7, c ≠ 0 → a
 (I.coroot (G c))=b (I.coroot (G (zT c)))
private theorem Ni : ∀ (n : ℕ) (K : List (Fin 7)), K.length ≤ n → (∀ s ∈ K, s ≠ 0) → ∀ {L₁ L₂},
 List.Forall₂ Mi L₁ L₂ → (L5 L₁ (single (Mo (K.map zT)) 1)) 1 = (L5 L₂ (single (Mo K) 1))
 1:=by
 have hk1:∀ (s:Fin 7) y,(IJ Z (Da s) y) 1=0:=fun s y=>by
  refine induction_linear y (by simp) (fun a b ha hb=>by simp[map_add,ha,hb]) fun u c=> ?_
  rw[show single u c=c•single u (1:ℚ) by simp,M9];unfold IJ
  rw[M5,MF];split_ifs with hp
  · simp only[Finsupp.coe_smul,Pi.smul_apply,MD,mul_eq_zero];right
    refine single_eq_of_ne' fun h=> ?_
    have hl:=KS Z u (Da s) hp
    rw[h,show weylLength Z (1:I.weylGroup)=0 from (Du 0).2.1] at hl;omega
  · simp
 have hcm:∀ (s:Fin 7) L x,L5 L (IJ Z (Da s) x) =IJ Z (Da
  s) (L5 (L.map (IF I (G s))) x) +
   ((L7 s L).map fun p=>p.1•L5 p.2 x).sum:=fun s L=>by
  induction L with
  | nil => intro x;simp[L5,L7]
  | cons χ L ih =>
   intro x;dsimp only[L5,L7,Y] at ih ⊢;rw[ih x,MB,KK,map_list_sum]
   simp only[List.map_cons,List.sum_cons,List.map_map,Function.comp_def,L5,Y,M9]
   dsimp only[Da];abel
 have hdr:∀ {s:Fin 7},s≠0→∀ {L₁ L₂},List.Forall₂ Mi L₁ L₂ →
   List.Forall₂ (fun p q=>p.1=q.1∧List.Forall₂ Mi p.2 q.2)
    (L7 (zT s) L₁) (L7 s L₂):= by
  intro s hs L₁ L₂ h;induction h with
  | nil => exact .nil
  | @cons a b M₁ M₂ hab hM ih =>
   refine .cons ⟨by simpa[Mj] using hab (zT s) (Mk hs),?_⟩ ?_
   · rw[List.forall₂_map_left_iff,List.forall₂_map_right_iff]
     refine hM.imp fun φ ψ hφ c hc=> ?_
     simp only[IF,LinearMap.sub_apply,LN,smul_eq_mul,hφ c hc,show φ (I.coroot
      (G (zT s))) =
       ψ (I.coroot (G s)) by
        simpa[Mj] using hφ (zT s) (Mk hs),
      show ∀ u v:Fin 7,I.root' (G u) (I.coroot (G
       v))=(Ao u v:ℚ) from DY]
     rw[← Nc hs (Mk hc),Mj]
   · rw[List.forall₂_map_left_iff,List.forall₂_map_right_iff]
     exact ih.imp fun _ _ hp=>⟨hp.1,.cons hab hp.2⟩
 have her:∀ (M:List (Fin 7)),(∀ c∈M,c≠0)→∀ t,t≠0 → ¬Z.IsPos ((Mo M).1.indexEquiv (G
  t))→∃ i<M.length,Mo (M.eraseIdx i)=Mo M*DQ t ∧
   Mo ((M.eraseIdx i).map zT)=Mo (M.map zT)*DQ (zT t):=fun M=>by
  induction M with
  | nil => intro _ t _ hn;exact absurd (Hy Z (Da t)) hn
  | cons a as ih =>
   intro hM t ht hn;have has:∀ c∈as,c≠0:=fun c hc=>hM c (List.mem_cons_of_mem a hc)
   by_cases hp:Z.IsPos ((Mo as).1.indexEquiv (G t))
   · refine⟨0,by simp,NW a t (Mo as) ?_,NW (zT a) (zT t) (Mo (as.map zT)) ?_⟩
     · by_contra h;exact hn (II Z (Da a) hp h)
     · by_contra h;exact(mt (Ng (a :: as) hM t ht).mp hn)
        (II Z (Da (zT a)) ((Ng as has t ht).mpr hp) h)
   · rcases ih has t ht hp with ⟨i,hl,e1,e2⟩
     exact⟨i+1,by simp[hl],by simp[List.eraseIdx_cons_succ,Mo,e1,MI],
      by simp[List.eraseIdx_cons_succ,Mo,e2,MI]⟩
 intro n;induction n with
 | zero =>
  intro K hK _ L₁ L₂ hL;rw[List.eq_nil_of_length_eq_zero (show K.length=0 by omega)]
  cases hL with
  | nil => rfl
  | cons _ _ =>
   have hz:∀ φ Ms,L5 (φ :: Ms) (single 1 1)=0:=fun φ Ms=>by
    induction Ms generalizing φ with
    | nil => simpa[L5] using Ns φ le_rfl
    | cons ψ Ms ih => change Y φ (L5 (ψ :: Ms) (single 1 1))=0;rw[ih ψ,map_zero]
   dsimp only[List.map,Mo];rw[hz,hz]
 | succ n ih =>
  intro K hKn hK0 L₁ L₂ hL;rcases K.eq_nil_or_concat with rfl | ⟨K',s,rfl⟩
  · exact ih [] (by simp) (by simp) hL
  simp only[List.concat_eq_append,List.length_append,List.length_singleton,List.map_append,
   List.map_singleton] at hKn hK0 ⊢
  have hs:s≠0:=hK0 s (by simp)
  have hK':∀ c∈K',c≠0:=fun c hc=>hK0 c (List.mem_append_left _ hc);rw[Nr,Nr]
  by_cases hp:Z.IsPos ((Mo K').1.indexEquiv (G s))
  · rw[NU _ s hp,NU _ (zT s) ((Ng K' hK' s hs).mpr hp),hcm,hcm,Finsupp.add_apply,
     Finsupp.add_apply,hk1,hk1,MR,MR]
    have hls:∀ {A B:List (ℚ×List (Dual ℚ (Fin 7→ℚ)))},
      List.Forall₂ (fun p q=>p.1=q.1∧List.Forall₂ Mi p.2 q.2) A B →
      ((A.map fun p=>p.1•L5 p.2 (single (Mo (K'.map zT)) 1)).sum) 1 =
      ((B.map fun q=>q.1•L5 q.2 (single (Mo K') 1)).sum) 1:= by
     intro A B h;induction h with
     | nil => rfl
     | cons hp _ ihs =>
      simp only[List.map_cons,List.sum_cons,Finsupp.add_apply,Finsupp.coe_smul,Pi.smul_apply,MD,
       hp.1,ih K' (by omega) hK' hp.2,ihs]
    exact hls (hdr hs hL)
  · rcases her K' hK' s hs hp with ⟨i,_,e1,e2⟩;have hl:=List.length_eraseIdx_le K' i
    rw[← e1,← e2];exact ih _ (by omega) (fun c hc=>hK' c (List.mem_of_mem_eraseIdx hc)) hL
private theorem N5 {R : Type*} [CommRing R] (h : R) (y : ℕ → R) (hp : ∀ r, 1 ≤ r → r ≤ 4 → ∑ i ∈
 range 5, y i ^ (2 * r) = -h ^ (2 * r)) : (∑ i ∈ range 5, ((h + y i) ^ 9 + (h - y i) ^ 9) = -500 *
 h ^ 9) ∧ (∑ m ∈ range 32, (h + ∑ i ∈ range 5, (if m.testBit i then (-1 : R) else 1) * y i) ^ 9 =
 253952 * h ^ 9):=by
 let p r n:=∑ i∈range n,y i^(2*r);let g2 n:=3*p 1 n^2-2*p 2 n
 let g3 n:=15*p 1 n^3-30*p 1 n*p 2 n+16*p 3 n
 let g4 n:=105*p 1 n^4-420*p 1 n^2*p 2 n+140*p 2 n^2 +
  448*p 1 n*p 3 n-272*p 4 n
 let bf (n m:ℕ):=h+∑ i∈range n,(if m.testBit i then (-1:R) else 1)*y i
 have stp:∀ n k,∑ m∈range (2^(n+1)),bf (n+1) m^k =
   ∑ m∈range (2^n),((bf n m+y n)^k+(bf n m-y n)^k):=fun n k=>by
  rw[MT,two_mul,NZ _ (2^n) (2^n),← M7]
  refine V rfl fun m hm=> ?_
  have t1:bf (n+1) m=bf n m+y n:= by
   simp[bf,M6,Nat.testBit_lt_two_pow (mem_range.mp hm),MO]
  have t2:bf (n+1) (m+2^n)=bf n m-y n:= by
   dsimp only[bf];rw[sum_range_succ,Nat.add_comm m (2^n),Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow (LL.1 hm),Bool.not_false,LM rfl,
    V rfl fun i hi=>by rw[Nat.testBit_two_pow_add_gt (LL.1 hi)]]
   ring
  rw[t1,t2]
 have hc:∀ n,(let S k:=∑ m∈range (2^n),bf n m^k
   S 1=2^n*h∧S 3=2^n*(h^3+3*h*p 1 n) ∧
   S 5=2^n*(h^5+10*h^3*p 1 n+5*h*g2 n) ∧
   S 7=2^n*(h^7+21*h^5*p 1 n+35*h^3*g2 n+7*h*g3 n) ∧
   S 9=2^n*(h^9+36*h^7*p 1 n+126*h^5*g2 n+84*h^3*g3 n +
    9*h*g4 n)):=fun n=>by
  induction n with
  | zero => simp[bf,p,g2,g3,g4]
  | succ n ih =>
   rcases ih with ⟨i1,i3,i5,i7,i9⟩;dsimp only at i1 i3 i5 i7 i9 ⊢
   have hp':∀ r,p r (n+1)=p r n+y n^(2*r):=fun r=>sum_range_succ _ n
   have e2:g2 (n+1)=g2 n+6*p 1 n*y n^2+y n^4:= by simp only[g2,hp'];ring
   have e3:g3 (n+1)=g3 n+15*g2 n*y n^2+15*p 1 n*y n^4+y n^6:= by
    simp only[g3,g2,hp'];ring
   have e4:g4 (n+1)=g4 n+28*g3 n*y n^2+70*g2 n*y n^4 +
    28*p 1 n*y n^6+y n^8:= by simp only[g4,g3,g2,hp'];ring
   refine⟨(stp n 1).trans ?_,(stp n 3).trans ?_,(stp n 5).trans ?_,(stp n 7).trans ?_,(stp n
    9).trans ?_⟩
   · simp_rw[show ∀ a:R,(a+y n)^1+(a-y n)^1=2*a^1 from fun _=>by ring,
      ← Finset.mul_sum,i1];ring
   · simp_rw[show ∀ a:R,(a+y n)^3+(a-y n)^3=2*a^3+6*y n^2*a^1 from
      fun _=>by ring,M7,← Finset.mul_sum,i3,i1,hp' 1];ring
   · simp_rw[show ∀ a:R,(a+y n)^5+(a-y n)^5=2*a^5+20*y n^2*a^3 +
      10*y n^4*a^1 from fun _=>by ring,M7,← Finset.mul_sum,i5,i3,i1,
      hp' 1,e2];ring
   · simp_rw[show ∀ a:R,(a+y n)^7+(a-y n)^7=2*a^7+42*y n^2*a^5 +
      70*y n^4*a^3+14*y n^6*a^1 from fun _=>by ring,M7,
      ← Finset.mul_sum,i7,i5,i3,i1,hp' 1,e2,e3];ring
   · simp_rw[show ∀ a:R,(a+y n)^9+(a-y n)^9=2*a^9+72*y n^2*a^7 +
      252*y n^4*a^5+168*y n^6*a^3+18*y n^8*a^1 from fun _=>by ring,
      M7,← Finset.mul_sum,i9,i7,i5,i3,i1,hp' 1,e2,e3,e4];ring
 have p1:=hp 1 le_rfl (by omega);have p2:=hp 2 (by omega) (by omega)
 have p3:=hp 3 (by omega) (by omega);have p4:=hp 4 (by omega) le_rfl
 refine⟨by
   simp_rw[show ∀ i,(h+y i)^9+(h-y i)^9=2*h^9+72*h^7*y i^2 +
    252*h^5*y i^4+168*h^3*y i^6+18*h*y i^8 from fun _=>by ring,
   M7,sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,p1,p2,p3,p4]
   norm_num;ring,?_⟩
 have h9:=(hc 5).2.2.2.2;dsimp only[p,g2,g3,g4] at h9
 rw[p1,p2,p3,p4] at h9;exact h9.trans (by ring)
private def x : ℕ → ℕ → ℤ
 | 0, 1 => -1 | 0, 2 => 1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => -1 | 2, 3 => 1 | 2, 4 => -1
 | 3,4 => 1 | 3,5=> -1 | 4,5=>1 | 4,6=> -1 | 5,6=>1 | _,_=>0
private def Mq (a c : ℕ) : ℤ := if beq c 0 then -1 else 2 * x a c
private def Me (m : ℕ) : ℕ := (m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2 + m / 16 % 2) % 2
private def LA (m s : ℕ) : ℤ := x 5 s + cond (beq (m % 2) 1) (-1) 1 * x 0 s +cond (beq
 (m/2%2) 1) (-1) 1*x 1 s+cond (beq (m/4%2) 1) (-1) 1*x 2 s +cond (beq (m/8%2) 1) (-1)
 1*x 3 s+cond (beq (m/16%2) 1) (-1) 1*x 4 s
private def L8 (m s : ℕ) : ℤ:=cond (beq m 0) 0 (cond (ble (m+1) 6) (2*x 5 s+2*x (m-1)
 s) (cond (ble (m+1) 11) (2*x 5 s-2*x (m-6) s) (LA (2*(m-11)+Me (2*(m-11))) s)))
private def Ls : ℕ := 484399053104314663977667236639207039274
private theorem Nv {r : ℕ} (hr : 1 ≤ r) : (∑ i : Fin 5, C2 (T (x i.1)) ^ (2 * r)).1 (B
 15) = (-(C2 (T (x 5)) ^ (2 * r))).1 (B 15):=by
 let K:List (Fin 7):=[5,4,3,2,1,3,4,5,6];let S:Finset (Fin 7):=univ.erase 0
 have hK:∀ s∈K,s∈S:= by
  simp only[K,S,List.mem_cons,List.not_mem_nil,or_false,mem_erase,mem_univ,and_true]
  rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)<;>simp[Fin.ext_iff]
 let sw (i a:ℕ):=if ble i 1 then (if ble a 1 then 1-a else a)
  else if beq a (i-1) then i else if beq a i then i-1 else a
 let sg (i a:ℕ):ℤ:=if beq i 1&&ble a 1 then -1 else 1
 have hb:(W 6 fun i=>W 6 fun a=>
  ble (sw i a+1) 6&&beq (sw i (sw i a)) a&&W 7 fun c=>
   LV (Mq a c-Mq a (i+1)*Ap (i+1) c) (sg i a*Mq (sw i a) c))=true:=rfl
 let f:Fin 6→Dual ℚ (Fin 7→ℚ):=fun a=>T (Mq a.1)
 have hv:=NQ S f (show 1≤2*r by omega) (fun s hs=>by
  have hs0:s.1≠0:=fun e=>Finset.ne_of_mem_erase hs (LB e)
  set i:=s.1-1;have hi:i<6:= by omega
  have ha:=fun a:Fin 6=>zN (zN hb i hi) a.1 a.2
  have hsg:∀ a:Fin 6,(sg i a.1:ℚ)^2=1:=fun a=>by
   dsimp only[sg];split_ifs<;>norm_num
  refine⟨Ld (sw i) fun a=>(zA (ha a)).1,fun a=>(sg i a.1:ℚ),
   fun a=>⟨hsg a,by rw[pow_mul,hsg a,one_pow]⟩,fun a=>Az fun c=> ?_⟩
  dsimp only[f];rw[B0,← B1,y,y]
  have hc:=zE (zN (zA (ha a)).2 c.1 c.2)
  rw[show i+1=s.1 by omega] at hc;exact_mod_cast hc) K hK
 have hcg:∀ a:Fin 6,(Y (f a)^(2*r)) (single (Mo K) 1) =
  ((2:ℚ)^(2*r))•(Y (T (x a.1))^(2*r)) (B 15):=fun a=>by
  rw[show (2:ℚ)^(2*r)•(Y (T (x a.1))^(2*r)) (B 15) =
   (Y ((2:ℚ)•T (x a.1))^(2*r)) (single (Mo K) 1) by
    rw[Mp,smul_pow];rfl]
  refine No S 9 K le_rfl hK (2*r) _ _ fun s hs=> ?_
  have hs0:beq s.1 0=false:=I1 fun e=>Finset.ne_of_mem_erase hs (LB e)
  simp[f,Mq,y,hs0]
 simp_rw[hcg,← M8] at hv
 have h0:=(smul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (by norm_num))
 rw[sum_univ_castSucc] at h0;rw[MW];exact eq_neg_of_add_eq_zero_left h0
private theorem Mt : DQ 1 * DQ 2 = DQ 2 * DQ 1 := eq_of_mul_inv_eq_one
 (E2 (by
  classical
  have hi : ∀ a : Fin 7, (DQ a)⁻¹ = DQ a := fun a =>
   inv_eq_of_mul_eq_one_right (KP (G a))
  rw [mul_inv_rev, hi 1, hi 2]; unfold weylLength inversionSet
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hm => ?_)
  rcases (LK.1 hm).2 with ⟨hp, hn⟩; have hl := (EB i).mp hp
  have hb : (W 63 fun k =>
   beq (DT 1 (DT 2 (DT 1 (DT 2 k)))) k) = true := rfl
  refine hn ((EB _).mpr ?_)
  change ((DQ 1).1.indexEquiv ((DQ 2).1.indexEquiv ((DQ 1).1.indexEquiv ((DQ 2).1.indexEquiv
   i)))).1 < 63
  rw [NX, NX, NX, NX]; dsimp only [Fin.val_one, Fin.val_two]
  rwa [zQ (zN hb i.1 hl)]))
private theorem KY : (La [(0, 2)] (Lb^[9] (Mg (Mb 15))) && Lt Ls && W 27 fun m =>
 W 6 fun a => LV (2 * DU (a + 1) (L (Au.z m))) (L8 ((Ls >>> (5 * m)) %
 32) (a + 1))) = true := rfl
private theorem Nl : S.1 (B 15) = (-1 : ℚ) • B 0:=by
 let K:List (Fin 7):=[5,4,3,2,1,3,4,5,6];have hw:Dm 15=Mo K:=rfl
 have hK0:∀ s∈K,s≠0:= by
  simp only[K,List.mem_cons,List.not_mem_nil,or_false]
  rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)<;>simp[Fin.ext_iff]
 have hKt:Mo (K.map zT)=Mo K:= by
  change Mo [5,4,3,1,2,3,4,5,6]=_;simp only[K,Mo,← MI]
  rw[mul_assoc (DQ 5*DQ 4*DQ 3) (DQ 1) (DQ 2),Mt,← MI]
 have hp9:∀ χ,(Y χ^9) (B 15)=((Y χ^9) (B 15)) 1•B 0 ∧
   H ((Y χ^9) (B 15))=(Y χ^9) (B 15):=fun χ=>
  NG fun u hu=>by have :=(Nq χ 9 9 (Nu 15) u hu).2;omega
 rcases zA KY with ⟨k15a,hpd⟩;rcases zA k15a with ⟨k15h,k15p⟩
 have hh9:(Y Bz^9) (B 15)=(2:ℚ)•B 0:= by
  rw[← (hp9 Bz).2];exact N7 9 15 2 k15h
 have hy5:T (x 5)=Bz:=C1.symm ▸ L6 rfl;let σ:=Ly Ls k15p
 have h512:(512:ℚ)•(CA 9).1 (B 15) =
   ∑ n:Fin 27,(Y (T (L8 n.1))^9) (B 15):= by
  rw[Lw,M8,← Equiv.sum_comp σ fun n=>(Y (T (L8 n.1))^9) (B 15)]
  refine V rfl fun m _=> ?_
  rw[show (512:ℚ)•(Y _^9) (B 15) =
   (Y ((2:ℚ)•I.root' (Aq m))^9) (single (Mo K) 1) by
    rw[Mp,smul_pow];norm_num;rfl]
  refine No (univ.erase 0) 9 K le_rfl (fun s hs=>mem_erase.mpr ⟨hK0 s hs,mem_univ s⟩) 9 _ _ fun s
   hs=> ?_
  have hs0:s.1≠0:=fun e=>Finset.ne_of_mem_erase hs (LB e)
  rw[LN,show I.root' (Aq m)=_ from DO ⟨Au.z m.1,
   Av m.1 m.2⟩,y,y,MD]
  have hc:=zE (zN (zN hpd m.1 m.2) (s.1-1) (by omega))
  rw[show s.1-1+1=s.1 by omega] at hc;exact_mod_cast hc
 rcases N5 (Lm (B 15) (C2 (T (x 5))))
  (fun i=>Lm (B 15) (C2 (T (x i)))) (fun r h1 _=>by
   rw[← Ma]
   simp only[← map_pow,← MA,← map_neg];exact Ll.mpr (Nv h1)) with ⟨hvq,hcq⟩
 rw[← Ma] at hvq hcq;simp_rw[← Ma (n:=5)] at hcq
 have qv:∀ (u:D) (c:ℤ),Lm (B 15) u=(c:ℤ)*Lm (B 15) (C2 (T (x 5)))^9 →
   u.1 (B 15)=(2*c:ℚ)•B 0:=fun u c h=>by
  rw[show (c:D ⧸ L1 (B 15))*_=(c:ℚ)•_ by
   rw[Algebra.smul_def,map_intCast],← map_pow,← map_smul] at h
  refine(Ll.mp h).trans ?_;change (c:ℚ)•(Y (T (x 5))^9) (B 15)=_
  rw[hy5,hh9,MC];exact LS (· •B 0) (by ring)
 have hva:(∑ i:Fin 5,((Y (T (L8 (i.1+1)))^9) (B 15) +
   (Y (T (L8 (i.1+6)))^9) (B 15)))=(-512000:ℚ)•B 0:= by
  simp only[← MB,← map_sub,← map_pow,← MA] at hvq
  have ha:=LS ((512:ℚ)• ·) (qv _ (-500) (by rwa [Int.cast_neg,Int.cast_ofNat]))
  rw[MW,M8,MC] at ha
  refine(V rfl fun i _=> ?_).trans (ha.trans (by norm_num))
  have e1:T (L8 (i.1+1))=(2:ℚ)•(T (x 5)+T (x i.1)):= by
   rw[← Ay,← Int.cast_two,← B1]
   exact L6 (zN (f:=fun k=>W 7 fun s=>LV (L8 (k+1) s) (2*(x 5 s+x k s)))
    rfl i.1 i.2)
  have e2:T (L8 (i.1+6))=(2:ℚ)•(T (x 5)-T (x i.1)):= by
   rw[← B2,← Int.cast_two,← B1]
   exact L6 (zN (f:=fun k=>W 7 fun s=>LV (L8 (k+6) s) (2*(x 5 s-x k s)))
    rfl i.1 i.2)
  change _=(512:ℚ)•((Y (T (x 5)+T (x i.1))^9) (B 15) +(Y (T (x 5)-T
   (x i.1))^9) (B 15))
  rw[e1,e2,Mp,Mp,smul_pow,smul_pow,MH];norm_num
 let F (k:ℕ):=(Y (T (LA k))^9) (B 15)
 have hsp:(∑ m:Fin 32,F m.1)=(507904:ℚ)•B 0:= by
  have htb:∀ n i,n.testBit i=beq (n/2^i%2) 1:=fun n i=>by
   induction i generalizing n with
   | zero =>
    rw[Nat.testBit_zero,MV,Nat.div_one];rcases LP n with h | h<;>rw[h]<;>rfl
   | succ i ih => rw[Nat.testBit_succ,ih (n/2),MT,Nat.div_div_eq_div_mul]
  have hd:∀ m:Fin 32,Lm (B 15) (C2 (T (LA m.1))) =Lm (B 15) (C2 (T (x 5)))+∑
   i:Fin 5,
     (if m.1.testBit i.1 then (-1:D ⧸ L1 (B 15)) else 1) *
      Lm (B 15) (C2 (T (x i.1))):=fun m=>by
   have hde:T (LA m.1)=T (x 5)+∑ i:Fin 5,
     ((if m.1.testBit i.1 then (-1:ℤ) else 1:ℤ):ℚ)•T (x i.1):=Az fun s=>
    by simp only[htb,LA,Bool.cond_eq_ite,y,Fin.sum_univ_five,Fin.isValue,
        Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 5).1=3 from rfl,
        show (4:Fin 5).1=4 from rfl,MV,Nat.div_one,Nat.reducePow,
        LinearMap.add_apply,LN,MD]
       push_cast;ring
   rw[hde,MB,MB,MA,MA]
   exact LS _ (V rfl fun i _=>by split_ifs<;>simp)
  simp_rw[← hd,← map_pow,← map_sum] at hcq
  have ha:=qv _ 253952 (by rwa [Int.cast_ofNat]);rw[MW] at ha;exact ha.trans (by norm_num)
 have hfl:∀ q:Fin 16,F (2*q.1+1)=F (2*q.1):=fun q=>by
  have hb:(W 16 fun q=>W 7 fun c=>
   LV (LA (2*q+1) c) (LA (2*q) (Md c)))=true:=rfl
  have hc:∀ n χ,(Y χ^n) (B 15)=L5 (List.replicate n χ) (single (Mo K) 1):=fun n χ=>
   by induction n with
      | zero => exact LS (fun u=>single u (1:ℚ)) hw
      | succ n ih => rw[MT,M3,ih];rfl
  have ht:=Ni 9 K le_rfl hK0 (L₁:=List.replicate 9 (T (LA (2*q.1+1)))) (L₂:=List.replicate
   9 (T (LA (2*q.1))))
   (by have hr:Mi (T (LA (2*q.1+1))) (T (LA (2*q.1))):=fun c _=>by
        simp only[y,Ml];exact_mod_cast zE (zN (zN hb q.1 q.2) c.1 c.2)
       have hf:∀ n,List.Forall₂ Mi (List.replicate n _) (List.replicate n _):=fun n=>by
        induction n with | zero=>exact .nil | succ _ ih=>exact .cons hr ih
       exact hf 9)
  rw[hKt,← hc 9,← hc 9] at ht
  exact((hp9 _).1.trans (LS (· •B 0) ht)).trans (hp9 _).1.symm
 have h2n:∀ n,∑ m∈range (2*n),F m=∑ q∈range n,(F (2*q)+F (2*q+1)):= by
  intro n;induction n with
  | zero => simp
  | succ n ih => rw[Nat.mul_succ,M6,M6,ih,M6,MO]
 rw[Ma,h2n 16,← Ma,V rfl (fun q _=>show F (2*q.1)+F (2*q.1+1) =
   (2:ℚ)•F (2*q.1+Me (2*q.1)) by
    rcases LP (2*q.1%2+2*q.1/2%2+2*q.1/4%2+2*q.1/8%2+2*q.1/16%2)
     with h | h<;>simp only[Me,h,MQ,hfl q,two_smul]),← Finset.smul_sum] at hsp
 have h16:(∑ q:Fin 16,(Y (T (L8 (q.1+11)))^9) (B 15))=(253952:ℚ)•B 0:= by
  have he:(∑ q:Fin 16,(Y (T (L8 (q.1+11)))^9) (B 15)) =
    ∑ q:Fin 16,F (2*q.1+Me (2*q.1)):=V rfl fun q _=>
   LS (fun φ=>(Y φ^9) (B 15)) (L6 (zN (f:=fun k=>W 7 fun s=>
    LV (L8 (k+11) s) (LA (2*k+Me (2*k)) s)) rfl q.1 q.2))
  rw[he,← inv_smul_smul₀ (two_ne_zero' ℚ) (∑ q:Fin 16,_),hsp,MC];norm_num
 let G (k:ℕ):=(Y (T (L8 k))^9) (B 15);change _=∑ n:Fin 27,G n.1 at h512
 rw[Ma,show (27:ℕ)=11+16 from rfl,NZ G 11 16,show (11:ℕ)=6+5 from rfl,NZ G 6 5,show (6:ℕ)=1+5
  from rfl,NZ G 1 5,sum_range_one,add_assoc (G 0),← sum_add_distrib,← Ma,← Ma,
  show G 0=0 from by
   dsimp only[G]
   rw[show L8 0=fun _=>0 from rfl,B3,
    show Y 0=0 from map_zero (KE Z)];simp,
  zero_add,hva,h16,← add_smul] at h512
 change (504:ℚ)⁻¹•(CA 9).1 (B 15)=_;have :=LS ((504*512:ℚ)⁻¹• ·) h512
 simp only[MC] at this;convert this using 2<;>norm_num
private def Mm (n : ℕ) : ℤ := if beq n 49 then 2 else if beq n 50 then -3 else 0
private theorem ND :
 (let h (k : ℕ) (p1 p2 q1 q2 q3 r : ℤ) :=
  let t8 := Lb^[8] (Mg (Mb k)); let t13 := Lb^[5] t8
  La [(16, q1), (17, q2), (18, q3)] t8 && La [(5, p1), (6, p2)] t13 &&
  La [(0, r)] (Lb^[5] t13)
  h 40 221 299 16 31 2 520 && h 41 319 429 26 42 5 748 && h 42 507 683 40 68 7 1190) = true := rfl
private theorem KZ :
 (let t1 := Lb^[1] (Mg (Mb 18)); let t5 := Lb^[4] t1
  La [(15, 1)] t1 && La [(5, 1), (6, 1)] t5 && La [(0, 2)] (Lb^[5] t5) &&
  La [(16, -56), (17, -99), (18, -9)] (Lb^[12] (Mg Mm)) &&
  La [(49, 2), (50, -3)] (Mg Mm)) = true := rfl
private theorem Nm : H ((E ^ 2).1 (B 16)) = (6 : ℚ) • B 0 ∧ H ((E ^ 2).1 (B 17)) = (-2
 : ℚ) • B 0 ∧ H ((E ^ 2).1 (B 18)) = (-12 : ℚ) • B 0:=by
 rcases Nh with ⟨_,_,_,hu2,_,hu3,_⟩
 have uc:∀ x,H ((E^2).1 x)=H ((E^2).1 (H x)):=fun x=>by
  rw[sq,← NK,M1,M1 x,← M1 (E.1 (H x)),NK]
 have uv:∀ k:Fin 56,Dn k.1=10→∃ s:ℚ,H ((E^2).1 (B k))=s•B 0:=
  fun k hl=>by
   have hE x:E.1 x=(24:ℚ)⁻¹•(CA 5).1 x:=rfl
   have h0:∀ u∈((E^2).1 (B k)).support,weylLength Z u=0:=fun u hu=>by
    rw[sq,← NK,hE (E.1 (B k))] at hu
    have h5:∀ v∈(E.1 (B k)).support,weylLength Z v=5:=fun v hv=>by
     rw[hE] at hv;have :=(NR 5 10 (hl ▸ Nu k) v (support_smul hv)).2;omega
    have :=(NR 5 5 h5 u (support_smul hu)).2;omega
   exact⟨_,(NG h0).2.trans (NG h0).1⟩
 rcases uv 16 rfl with ⟨s16,h16⟩;rcases uv 17 rfl with ⟨s17,h17⟩;rcases zA KZ with ⟨k180,_⟩
 rcases zA k180 with ⟨k18a,kvu⟩;rcases zA k18a with ⟨k18b,k18_10⟩
 rcases zA k18b with ⟨k18_1,k18_5⟩;simp only[← Function.iterate_add_apply] at k18_5 k18_10
 have h18:H ((E^2).1 (B 18))=(-12:ℚ)•B 0:= by
  have t1:H ((A^10).1 (B 18))=(2:ℚ)•B 0:= by
   rw[← N9];exact N7 10 18 2 k18_10
  have t2:H ((A^5*E).1 (B 18))=(-1:ℚ)•B 0:= by
   rw[MJ,← NK,← N9,M1,Nw 5 18 1 1 k18_5];norm_num
  have t3:H ((A*S).1 (B 18))=(-1:ℚ)•B 0:= by
   rw[MJ,← NK,← pow_one A,← N9];rw[M2,NC 1 18 [(15,1)] (by simp) k18_1]
   simp[Nl,Lp]
  rw[Er];change H ((-2/3:ℚ)•_+(-6:ℚ)•_+(50/3:ℚ)•_)=_
  rw[MB,MB,M9,M9,M9,t1,t2,t3,MC,MC,MC,
   ← add_smul,← add_smul];norm_num
 have nd:([16,17,18]:List (Fin 56)).Nodup:= by simp[Fin.ext_iff]
 have q1:442*s16+748*s17+78*(-12)=220:= by
  have h:H ((E^2).1 ((Y Bz^17) (B 55)))=(220:ℚ)•B 0:= by
   rw[N9,NK,MJ];exact hu2
  rw[uc,NC 17 55 [(16,442),(17,748),(18,78)] nd (zA Kx).1] at h
  simp only[List.map,List.sum_cons,List.sum_nil,MQ,MB,M9,h16,h17,h18,MC,← add_smul] at h
  have :=Nt h;push_cast at this;linarith
 have q2 : -56*s16-99*s17-9*(-12)= -30:= by
  have h:H ((E^2).1 ((Y Bz^12) (E.1 (B 55))))=(-30:ℚ)•B 0:= by
   rw[N9,NK,NK,mul_comm (E^2),MI,← pow_succ];exact hu3
  have hv:(2:ℚ)•B 49+(-3:ℚ)•B 50=B9 Mm:= by
   simpa using (N6 Mm (Mg Mm) (fun _ hj=>Nd _ (by omega)) [(49,2),(50,-3)]
    (by simp[Fin.ext_iff]) (zA KZ).2).symm
  rw[uc,Lv,Nj,hv,NA 12 Mm [(16,-56),(17,-99),(18,-9)] nd kvu] at h
  simp only[List.map,List.sum_cons,List.sum_nil,MQ,MB,M9,h16,h17,h18,MC,← add_smul] at h
  have :=Nt h;push_cast at this;linarith
 have e6:s16=6:= by linarith
 have e7:s17= -2:= by linarith
 rw[e6] at h16;rw[e7] at h17;exact⟨h16,h17,h18⟩
private theorem Nn : H (S.1 (B 55)) = (-1 : ℚ) • B 40 + (-1 : ℚ) • B 41 + (1 : ℚ) • B
 42:=by
 rcases Nm with ⟨h16,h17,h18⟩;rcases Nh with ⟨_,_,hv,_,huv,_,hu2v⟩
 rcases zA ND with ⟨c01,c2⟩;rcases zA c01 with ⟨c0,c1⟩
 have c0_8:=(zA (zA c0).1).1;have c0_13:=(zA (zA c0).1).2;have c0_18:=(zA c0).2
 have c1_8:=(zA (zA c1).1).1;have c1_13:=(zA (zA c1).1).2;have c1_18:=(zA c1).2
 have c2_8:=(zA (zA c2).1).1;have c2_13:=(zA (zA c2).1).2;have c2_18:=(zA c2).2
 simp only[← Function.iterate_add_apply] at c0_13 c0_18 c1_13 c1_18 c2_13 c2_18
 set z:=S.1 (B 55);set c:=z (Dm 40);set d:=z (Dm 41);set e:=z (Dm 42)
 have hp:H z=c•B 40+(d•B 41+e•B 42):= by
  simpa using Lx z 18 (fun u hu=>by
   have :=(NR 9 27 (Nu 55) u (support_smul hu)).2;omega) [40,41,42]
   (by simp[Fin.ext_iff]) rfl
 have ev:∀ {r1 r2 r3 w:ℚ} (F:(I.weylGroup→₀ℚ) →ₗ[ℚ] I.weylGroup→₀ℚ) (m:ℕ),
  (∀ x,H (F x)=H (F (H x))) →H (F (H ((Y Bz^m) (B 40))))=r1•B 0 →H (F (H ((Y Bz^m)
  (B 41))))=r2•B 0 →H (F (H ((Y Bz^m) (B 42))))=r3•B 0 →H (F ((Y Bz^m) z))=w•B 0→
  c*r1+d*r2+e*r3=w:=
  fun F m hf g0 g1 g2 hw=>by
   rw[hf,Lv,hp] at hw;simp only[MB,M9,← hf] at hw
   rw[hf ((Y Bz^m) (B 40)),hf ((Y Bz^m) (B 41)),hf ((Y Bz^m) (B 42)),g0,g1,g2] at hw
   simp only[MC,← add_smul,← MO] at hw;exact Nt hw
 have e1:c*520+d*748+e*1190= -78:=ev .id 18 (Lv 0)
  (by simp[N7 18 40 520 c0_18,Lp])
  (by simp[N7 18 41 748 c1_18,Lp])
  (by simp[N7 18 42 1190 c2_18,Lp]) hv
 have e2:=ev E.1 13 M1 (Nw 13 40 221 299 c0_13) (Nw 13 41 319 429 c1_13)
  (Nw 13 42 507 683 c2_13) (by
   dsimp only[z];rw[N9,NK,NK,mul_comm E,MI];exact huv)
 have nd:([16,17,18]:List (Fin 56)).Nodup:= by simp[Fin.ext_iff]
 have f8:∀ (k:Fin 56) (p q r:ℤ),La [(16,p),(17,q),(18,r)] (Lb^[8] (Mg (Mb k.1)))=true →H
  ((E^2).1 (H ((Y Bz^8) (B k)))) =
   (p*6+q*(-2)+r*(-12):ℚ)•B 0:=fun k p q r hk=>by
  rw[NC 8 k [(16,p),(17,q),(18,r)] nd hk]
  simp only[List.map,List.sum_cons,List.sum_nil,MQ,MB,M9,h16,h17,h18,
   MC,← add_smul];exact LS (· •B 0) (by ring)
 have e3:=ev (E^2).1 8 (fun x=>by
  rw[sq,← NK,M1,M1 x,← M1 (E.1 (H x)),NK])
  (f8 40 16 31 2 c0_8) (f8 41 26 42 5 c1_8) (f8 42 40 68 7 c2_8) (by
   dsimp only[z];rw[N9,NK,NK,mul_comm (E^2),MI];exact hu2v)
 norm_num at e2 e3
 rw[hp,show c= -1 by linarith,show d= -1 by linarith,show e=1 by linarith,MO]
private def Mn (n : ℕ) : ℤ:=
 if beq n 40 then -1 else if beq n 41 then -1 else if beq n 42 then 1 else 0
private theorem Nx : La [(40, -1), (41, -1), (42, 1)] (Mg Mn) = true := rfl
private def Ln (d : ℕ) (p : ℤ × ℤ × ℤ) (m : ℕ) : ℤ:=p.1*BQ^[d] (Mb 55)
 m+p.2.1*BQ^[d-5] Mm m +p.2.2*BQ^[d-9] Mn m
private theorem NM (d : ℕ) (p : ℤ × ℤ × ℤ) : H ((Ba d p.1 p.2.1 p.2.2).1 (B 55)) = B9
 (Ln d p):=by
 have ht:H ((A^d).1 (B 55))=B9 (BQ^[d] (Mb 55)):= by
  rw[← N9,NY 55];exact E7 d _
 have hu:H ((A^(d-5)*E).1 (B 55))=B9 (BQ^[d-5] Mm):= by
  change H ((Y Bz^(d-5)) (E.1 (B 55)))=_
  rw[Lv,Nj,show (2:ℚ)•B 49+(-3:ℚ)•B 50=B9 Mm by
   simpa using (N6 Mm (Mg Mm) (fun _ hj=>Nd _ (by omega)) [(49,2),(50,-3)]
    (by simp[Fin.ext_iff]) (zA KZ).2).symm]
  exact E7 _ _
 have hv:H ((A^(d-9)*S).1 (B 55))=B9 (BQ^[d-9] Mn):= by
  change H ((Y Bz^(d-9)) (S.1 (B 55)))=_
  rw[Lv,Nn,show (-1:ℚ)•B 40+(-1:ℚ)•B 41+(1:ℚ)•B 42=B9 Mn by
   simpa[MO] using (N6 Mn (Mg Mn) (fun _ hj=>Nd _ (by omega))
    [(40,-1),(41,-1),(42,1)]
    (by simp[Fin.ext_iff]) Nx).symm]
  exact E7 _ _
 change H ((p.1:ℚ)•_+(p.2.1:ℚ)•_+(p.2.2:ℚ)•_)=_
 rw[MB,MB,M9,M9,M9,ht,hu,hv];unfold B9 B8 Ln
 simp only[M8,← M7,MC,← add_smul];refine V rfl ?_
 intro j _;congr 1;push_cast;rfl
private def MX (f : ℕ → ℤ × ℤ × ℤ) : ℕ → ℕ → U ℤ → U ℤ → U ℤ → U ℤ → U ℤ
 | 0, _, _, _, _, ac => ac
 | r+1,d,vh,vu,vv,ac =>
  match f d with
  | (a,b,c) =>
   let vu':=if ble 5 d then Lb vu else vu
   let vv':=if ble 9 d then Lb vv else vv
   match Mg fun m=>ac.z m+a*vh.z m+b*vu.z m+c*vv.z m with
   | .l x => MX f r (d+1) (Lb vh) vu' vv' (.l x)
   | .b x y => MX f r (d+1) (Lb vh) vu' vv' (.b x y)
private def MY (f : ℕ → ℤ × ℤ × ℤ) : U ℤ:=MX f 28 0 (Mg (Mb 55)) (Mg Mm) (Mg Mn) (.l
 0)
private theorem NP (f : ℕ → ℤ × ℤ × ℤ) : H ((∑ d ∈ range 28, Ba d (f d).1 (f d).2.1 (f
 d).2.2).1 (B 55)) = B9 (MY f).z:=by
 have ha:∀ r d (vh vu vv ac:U ℤ),(∀ k<56,vh.z k=BQ^[d] (Mb 55) k) →(∀ k<56,vu.z
  k=BQ^[d-5] Mm k) →(∀ k<56,vv.z k=BQ^[d-9] Mn k)→∀ m<56,
   (MX f r d vh vu vv ac).z m=ac.z m+∑ i∈range r,Ln (d+i) (f (d+i)) m:= by
  intro r;induction r with
  | zero => simp[MX]
  | succ r ih =>
   intro d vh vu vv ac hh hu hv m hm
   have he:MX f (r+1) d vh vu vv ac=MX f r (d+1) (Lb vh)
     (if ble 5 d then Lb vu else vu) (if ble 9 d then Lb vv else vv)
     (Mg fun k=>ac.z k+(f d).1*vh.z k+(f d).2.1*vu.z k +
      (f d).2.2*vv.z k):= by
    conv_lhs=>unfold MX
    rcases f d with ⟨a,b,c⟩;dsimp only
    generalize Mg (fun k=>ac.z k+a*vh.z k+b*vu.z k+c*vv.z k)=u
    cases u<;>rfl
   rw[he,ih (d+1) _ _ _ _
    (fun k hk=>by rw[iterate_succ_apply'];exact NB 1 vh _ hh k hk)
    (fun k hk=>by
     by_cases h5:5≤d
     · rw[LM (LF.2 h5),show d+1-5=d-5+1 by omega,
        iterate_succ_apply'];exact NB 1 vu _ hu k hk
     · rw[LO fun h=>h5 (zL h),show d+1-5=d-5 by omega];exact hu k hk)
    (fun k hk=>by
     by_cases h9:9≤d
     · rw[LM (LF.2 h9),show d+1-9=d-9+1 by omega,
        iterate_succ_apply'];exact NB 1 vv _ hv k hk
     · rw[LO fun h=>h9 (zL h),show d+1-9=d-9 by omega];exact hv k hk)
    m hm,Nd _ (by omega),sum_range_succ']
   simp only[MQ,Ln,hh m hm,hu m hm,hv m hm,show ∀ i,
    d+1+i=d+(i+1) from fun _=>by omega];abel
 rw[MW,MA];simp_rw[NM];unfold B9 B8;rw[Finset.sum_comm]
 refine V rfl fun m _=> ?_;rw[← Finset.sum_smul];congr 1
 have h0:∀ g:ℕ→ℤ,∀ k<56,(Mg g).z k=g k:=fun g _ hk=>Nd g (by omega)
 have hs:=ha 28 0 (Mg (Mb 55)) (Mg Mm) (Mg Mn) (.l 0) (h0 _) (h0 _) (h0 _) m.1 m.2
 change (MY f).z m.1=0+_ at hs;rw[MR] at hs;dsimp only;rw[hs];push_cast;rfl
private def zS : ℕ → ℤ × ℤ × ℤ
 | 3 => (3, 0, 0) | 4 => (-9, 0, 0) | 5 => (18, 0, 0) | 6 => (-30, 0, 0) | 7 => (45, 0, 0)
 | 8 => (-63,-6,0) | 9=>(85,45,5) | 10=>(-115,-180,-50) | 11=>(160,495,275)
 | 12 => (-220,-990,-1100) | 13=>(220,990,4400) | 14=>(275,3300,-19250)
 | 15 => (-2750,-24750,77000) | 16=>(10175,89100,-242000)
 | 17 => (-22550,-196350,514250) | _=>(0,0,0)
private def c (k : ℕ) : ℤ × ℤ × ℤ := (Ah.z k, Ai.z k, Aj.z k)
private def Lk (d : ℕ) : ℤ × ℤ × ℤ := Jy (fun k => Bc d (c k) (zS (d - k))) (d +1)
private def MZ : U ℤ → Bool
 | .l _ => false
 | .b x y => W 56 fun m=>LV ((U.b x y).z m) (3*DW m)
private theorem N8 (z : I.weylGroup →₀ ℚ) : ((AC Z v).toList.map
 I.root').foldr (fun χ ac => ac + KD Z χ ac) z = ∑ k ∈ range 28, (Ag k).1
 z:=by
 rw[FA Z _ 28
  (by rw[List.length_map,length_toList,Aw];omega) z]
 refine V rfl fun k _=> ?_
 have hp:(((AC Z v).toList.map I.root').map (KC Z)).Perm Db:=
  by rw[List.map_map];exact At.map _
 rw[F4 hp k];rfl
private theorem NN (n : ℕ) (hn : n < 28) : (((c n).2.1 : ℚ) = 0 ∨ 5 ≤ n) ∧ (((c n).2.2 : ℚ) = 0
 ∨ 9 ≤ n) ∧ (((zS n).2.1 : ℚ) = 0 ∨ 5 ≤ n) ∧ (((zS n).2.2 : ℚ) = 0 ∨ 9 ≤ n):=by
 have hb:(W 28 fun n=>(ble 5 n || (LV (c n).2.1 0&&LV (zS n).2.1 0)) &&(ble 9 n ||
  (LV (c n).2.2 0&&LV (zS n).2.2 0)))=true:=rfl
 rcases zA (zN hb n hn) with ⟨h5,h9⟩;refine⟨?_,?_,?_,?_⟩
 · rcases or_eq_true_iff.1 h5 with h | h
   · exact Or.inr (zL h)
   · exact Or.inl (by exact_mod_cast zE (zA h).1)
 · rcases or_eq_true_iff.1 h9 with h | h
   · exact Or.inr (zL h)
   · exact Or.inl (by exact_mod_cast zE (zA h).1)
 · rcases or_eq_true_iff.1 h5 with h | h
   · exact Or.inr (zL h)
   · exact Or.inl (by exact_mod_cast zE (zA h).2)
 · rcases or_eq_true_iff.1 h9 with h | h
   · exact Or.inr (zL h)
   · exact Or.inl (by exact_mod_cast zE (zA h).2)
private theorem NO {r : ℕ} (hr : r < 28) {a b c : ℚ} (hb : b = 0 ∨ 5 ≤ r) (hc : c = 0 ∨ 9 ≤ r) :
 ∀ u ∈ ((Ba r a b c).1 (B 55)).support, weylLength Z u = 27 - r := fun u hu => by
 classical
 rcases mem_union.mp (support_add hu) with h12 | h3
 · rcases mem_union.mp (support_add h12) with h1 | h2
   · have :=(Nq Bz r 27 (Nu 55) u (support_smul h1)).2;omega
   · rcases hb with rfl | h5;· rw[zero_smul] at h2;exact absurd rfl (mem_support_iff.1 h2)
     have :=(Nq Bz (r-5) 22 (fun v hv=>by
      have :=(NR 5 27 (Nu 55) v (support_smul hv)).2;omega) u (support_smul h2)).2
     omega
 · rcases hc with rfl | h9;· rw[zero_smul] at h3;exact absurd rfl (mem_support_iff.1 h3)
   have :=(Nq Bz (r-9) 18 (fun v hv=>by
    have :=(NR 9 27 (Nu 55) v (support_smul hv)).2;omega) u (support_smul h3)).2;omega
private theorem NF : MZ (MY zS) = true := rfl
private theorem N4 : (1136933941500 : ℚ) • K3 (matherClass Z v Dh) =
 B9 (MY Lk).z:=by
 let sN r:=Ba r (zS r).1 (zS r).2.1 (zS r).2.2
 set S:D:=∑ d∈range 28,Ba d (zS d).1 (zS d).2.1 (zS d).2.2;have hsb:=NF
 have hsg:(3:ℚ)•B9 DW=H (S.1 (B 55)):= by
  rw[NP zS];unfold B9 B8;rw[M8];refine V rfl fun m _=> ?_
  rw[MC];congr 1
  generalize MY zS=t at hsb ⊢;cases t with | l _=>cases hsb | b x y=>
  have :=zE (zN hsb m.1 m.2);dsimp only;rw[this];push_cast;ring
 have hln:∀ (L:List (Dual ℚ (Fin 7→ℚ))) (q:ℚ) z,
   q•L.foldr (fun χ ac=>ac+KD Z χ ac) z =
    L.foldr (fun χ ac=>ac+KD Z χ ac) (q•z):=fun L q z=>by
  induction L with | nil=>rfl | cons _ _ ih=>simp[smul_add,← map_smul,ih]
 have h3:(3:ℚ)•K3 (matherClass Z v Dh) =
   H ((∑ k∈range 28,Ag k*S).1 (B 55)):= by
  rw[Ez,← M9,hln];dsimp only[H] at hsg ⊢
  rw[hsg,← IB Z BS _ fun j hj=>by
   have hp:=At.map I.root'
   exact(hp.map _).trans ((Ax j hj).trans hp.symm),N8,MW,MW];rfl
 have hhi:∀ k<28,∀ r<28,28≤k+r →
   ((Ag k*sN r).1 (B 55))=0:=fun k _ r hr hkr=>by
  rcases NN r hr with ⟨_,_,sb,sc⟩;by_contra hn;rcases support_nonempty_iff.2 hn with ⟨u,hu⟩
  have hck:Ag k=o ((As.map I.root').map C2) k:= by
   simp[Ag,Db,List.map_map,Function.comp_def]
  change u∈((Ag k).1 _).support at hu;rw[hck] at hu
  have hl:=(E1 _ k _ (27-r) (NO hr sb sc) u hu).1;omega
 have had:∀ (f:ℕ→ℕ→ I.weylGroup→₀ℚ) (N:ℕ),(∑ k∈range N,∑ r∈range (N-k),f k r) =
    ∑ d∈range N,∑ k∈range (d+1),f k (d-k):=fun f N=>by
  induction N with
  | zero => simp
  | succ N ih =>
   rw[sum_range_succ (f:=fun k=>∑ r∈range (N+1-k),f k r),Nat.add_sub_cancel_left,
    sum_range_one,V rfl fun k hk=>by
     have :=LL.1 hk;rw[show N+1-k=N-k+1 by omega,M6],
    sum_add_distrib,ih,sum_range_succ (f:=fun d=>∑ k∈range (d+1),f k (d-k)),
    sum_range_succ (f:=fun k=>f k (N-k)),Nat.sub_self,add_assoc]
 rw[show (1136933941500:ℚ)•K3 (matherClass Z v Dh) =
  (8259300*45885:ℚ)•(3:ℚ)•K3 (matherClass Z v Dh) by
   rw[MC];norm_num,h3,← map_smul,MW,Finset.smul_sum,map_sum,
  ← NP Lk,
  MW,map_sum]
 let F (k r:ℕ):=H (((8259300:ℚ)•(((45885:ℚ)•Ag k)*sN r)).1 (B 55))
 trans ∑ k∈range 28,∑ r∈range (28-k),F k r
 · refine V rfl fun k hk=> ?_;have hk':=LL.1 hk
   rw[show H ((8259300*45885:ℚ)•(Ag k*S).1 (B 55))=∑ r∈range 28,F k r by
    dsimp only[S];rw[EI,MW,M8,MA]
    refine V rfl fun r _=>LS H ?_
    rw[← NV];refine LS (fun u:D=>u.1 (B 55)) ?_
    rw[smul_mul_assoc,MC]]
   refine(sum_subset (range_mono (by omega)) fun r hr hnr=> ?_).symm
   have :=LL.1 hr;have :¬r<28-k:= by simpa using hnr
   dsimp only[F];rw[smul_mul_assoc,NV,NV,hhi k hk' r (by omega) (by omega),MG,
    MG,map_zero]
 rw[had F 28];refine V rfl fun d hd=> ?_;have hd':=LL.1 hd
 rw[show ∑ k∈range (d+1),F k (d-k)=H ((∑ k∈range (d+1),(8259300:ℚ) •
  (((45885:ℚ)•Ag k)*sN (d-k))).1 (B 55)) by rw[MW,MA]]
 refine LS (fun u:D=>H (u.1 (B 55))) ((V rfl fun k hk=> ?_).trans (Jz d _
  (d+1)).symm)
 have hkd:k≤d:=Nat.lt_succ_iff.1 (LL.1 hk)
 have hcs:(45885:ℚ)•Ag k*sN (d-k)=Ba k (c k).1 (c k).2.1 (c k).2.2 *
    sN (d-k):= by
  by_cases hb:k=23∨k=25
  · have ms:∀ r a,d-k=r+1→zS (r+1)=(a,0,0)→(45885:ℚ)•Ag k*sN (d-k) =
       Ba k (c k).1 (c k).2.1 (c k).2.2*sN (d-k):=fun r a hr hz=>by
     dsimp only[sN]
     rw[hr,hz,← Bs r a 0 0 (Or.inl rfl) (Or.inl rfl),← MI,mul_comm _ A,
      BN k (by omega),← Bs k _ _ _ (Or.inr (by omega)) (Or.inr (by omega)),
      mul_comm A,MI];rfl
    rcases (show d-k=0∨d-k=1∨d-k=2∨d-k=3∨d-k=4 by
     rcases hb with rfl | rfl<;>omega) with e | e | e | e | e
    · dsimp only[sN];rw[e,show zS 0=(0,0,0) from rfl];simp[Ba]
    · dsimp only[sN];rw[e,show zS 1=(0,0,0) from rfl];simp[Ba]
    · dsimp only[sN];rw[e,show zS 2=(0,0,0) from rfl];simp[Ba]
    · exact ms 2 3 e rfl
    · exact ms 3 (-9) e rfl
  · rw[Am k (by omega) ⟨fun h=>hb (Or.inl h),fun h=>hb (Or.inr h)⟩];rfl
 rcases NN k (by omega) with ⟨cb,cc,_,_⟩;rcases NN (d-k) (by omega) with ⟨_,_,sb,sc⟩
 have hm:=Br k (d-k) (c k).1 (c k).2.1 (c k).2.2 (zS (d-k)).1 (zS (d-k)).2.1 (zS
  (d-k)).2.2 cb cc sb sc
 dsimp only at hm;rw[hcs,hm,show k+(d-k)=d by omega]
 exact Bf d (c k) (zS (d-k))
private theorem Kw : (La [(3, 1)] (Lb^[1] (Mg (Mb 4))) && La [(1, 1)] (Lb^[1] (Mg (Mb
 2)))) = true := rfl
private theorem z0 : K3 (matherClass Z v r) = H (∑ k ∈ range 28, (Ag k).1 (B 55)):=by
 let _ :DecidableEq Z.support:=Classical.decEq _
 let _ :DecidableEq (Fin 126):=Classical.decEq _
 have h0:=AD Z EA De;dsimp only at h0
 have he:inversionSet Z r=AC Z v:=
  eq_of_subset_of_card_le (fun i hi=>by
   classical
   rcases (LK.1 hi).2 with ⟨hp,hn⟩
   refine LK.2 ⟨mem_univ _,hp,(EA i hp).resolve_left fun hz=>hn ?_⟩
   refine Hx Z (univ.erase v) (fun j hj=>De j (Finset.ne_of_mem_erase hj)) hp fun j hj=> ?_
   rwa [show j=v by by_contra h;exact hj (mem_erase.mpr ⟨h,mem_univ j⟩)])
   (by rw[Aw];exact(Dg:(inversionSet Z r).card=27).ge)
 have hJ:univ.erase v=BS:= by ext;simp[BS]
 rw[show AC Z v \ inversionSet Z r=∅ by simp[he],hJ] at h0
 simp only[toList_empty,List.map_nil,List.foldr_nil] at h0
 have hp:H (single r 1)=B 55:=M0 fun j hj=>De j (Finset.ne_of_mem_erase (hJ.symm ▸ hj))
 dsimp only[H] at hp ⊢;rwa [hp,N8] at h0
private theorem N3 : (45885 : ℚ) • K3 (matherClass Z v r) = B9 (MY c).z:=by
 rw[z0,MA,M8,← NP c,MW,MA]
 refine V rfl fun k hk=> ?_;have hk':=LL.1 hk;rw[← M9,← NV]
 by_cases hb:k=23∨k=25
 · set z1:=((45885:ℚ)•Ag k).1 (B 55)
   set z2:=(Ba k (c k).1 (c k).2.1 (c k).2.2).1 (B 55)
   have l1:∀ u∈z1.support,weylLength Z u=27-k:=fun u hu=>by
    have hck:Ag k=o ((As.map I.root').map C2) k:= by
     simp[Ag,Db,List.map_map,Function.comp_def]
    dsimp only[z1] at hu;rw[NV] at hu
    have :=(E1 _ k _ 27 (Nu 55) u (hck ▸ support_smul hu)).2;omega
   rcases NN k hk' with ⟨cb,cc,_,_⟩;have l2:=NO (a:=(c k).1) hk' cb cc
   have hh:H ((Y Bz^1) (H z1))=H ((Y Bz^1) (H z2)):= by
    rw[← Lv,← Lv,N9,N9,pow_one];dsimp only[z1,z2,c]
    rw[NK,NK,BN k (by omega),Bs k _ _ _ (Or.inr (by omega)) (Or.inr (by omega))]
   have uq:∀ a b:Fin 56,
    (W 56 fun n=>(([a]:List (Fin 56)).any fun j=>beq n j.1) || !(beq (Dn n)
     (27-k)))=true →
    La [(b,1)] (Lb^[1] (Mg (Mb a.1)))=true→H z1=H z2:=
    fun a b hl hs=>by
     have d1:H z1=z1 (Dm a)•B a:= by simpa using Lx z1 (27-k) l1 [a] (by simp) hl
     have d2:H z2=z2 (Dm a)•B a:= by simpa using Lx z2 (27-k) l2 [a] (by simp) hl
     rw[d1,d2,map_smul,map_smul,map_smul,map_smul,NC 1 a [(b,1)] (by simp) hs] at hh
     simp only[List.map,List.sum_cons,List.sum_nil,MQ,Int.cast_one,MF,B] at hh
     have hv:=LI hh (Dm b)
     simp only[Finsupp.smul_apply,single_eq_same,MD,MK] at hv;rw[d1,d2,hv]
   rcases hb with rfl | rfl
   · exact uq 4 3 rfl (zA Kw).1
   · exact uq 2 1 rfl (zA Kw).2
 · dsimp only[c];rw[Am k (by omega) ⟨fun h=>hb (Or.inl h),fun h=>hb (Or.inr h)⟩]
private def L9 (D : ℤ) (n : ℕ) (mp : U ℕ) : U ℤ → Bool
 | .l _ => false
 | .b x y =>
  W 28 fun j=>
  LV (Jx 56 fun k=>if beq (Dn k) j then (U.b x y).z k else 0)
   (if ble (j+1) n then D*(mp.z j:ℤ) else 0)
private theorem NL (w : I.weylGroup) (D : ℤ) (hD : D ≠ 0) (t : U ℤ) (hm : (D : ℚ)
 • K3 (matherClass Z v w) = B9 t.z) (n : ℕ) (hn : n ≤ 28) (mp : U ℕ) (hb
 : L9 D n mp t = true) (j : ℕ) : (matherPolynomial Z v w).coeff j = if j < n then (mp.z j
 : ℤ) else 0:=by
 have hmc:D•matherClass Z v w=∑ k:Fin 56,single (Dm k) (t.z k.1):=
  K5 (by
   have hs:∀ c:I.weylGroup→₀ℤ,K3 (D•c)=(D:ℚ)•K3 c:=
    fun c=>induction_linear c (by simp) (fun a b ha hb=>by simp[smul_add,ha,hb]) fun u a=>
     by simp[K6]
   rw[hs,hm,MA];simp_rw[K6];rfl)
 let lc:=linearCombination ℤ fun u:I.weylGroup=>
  (X:Polynomial ℤ)^weylLength Z u
 have hsp:∀ c,schubertPolynomial Z c=lc c:=fun c=>
  Finsupp.sum_congr fun _ _=>by simp[zsmul_eq_mul]
 have hl:=LS (fun c=>(lc c).coeff j) hmc
 simp only[lc,map_zsmul,MA,M5,zsmul_eq_mul,Polynomial.coeff_intCast_mul,Int.cast_id,
  Polynomial.finsetSum_coeff,coeff_X_pow] at hl
 rw[← hsp] at hl;change D*(matherPolynomial Z v w).coeff j=_ at hl
 have hr:(∑ k:Fin 56,t.z k.1*if j=weylLength Z (Dm k) then (1:ℤ) else 0) =
   ∑ k∈range 56,if beq (Dn k) j then t.z k else 0:=
  (V rfl fun k _=>by
   rw[(Du k).2.1];by_cases h:Dn k.1=j
   · simp[h]
   · simp[Ne.symm h,I1 h]).trans (Ma _ 56)
 have hsn:∀ m (g:ℕ→ℤ),Jx m g=∑ k∈range m,g k:=fun m g=>by
  induction m with | zero=>rfl | succ m ih=>rw[M6,← ih];rfl
 rw[hr,← hsn] at hl;refine mul_left_cancel₀ hD (hl.trans ?_)
 by_cases hj:j<28
 · cases t with
   | l _ => cases hb
   | b x y =>
    rw[zE (zN hb j hj)];by_cases h:j<n
    · simp[h,Nat.ble_eq.mpr h]
    · simp[h,Bool.eq_false_iff.2 fun e=>h (zL e)]
 · have hbl:(W 56 fun k=>ble (Dn k+1) 28)=true:=rfl
   rw[LO (by omega),MM,hsn];refine sum_eq_zero fun k hk=> ?_
   have :=zL (zN hbl k (LL.1 hk));simp[I1 (show Dn k≠j by omega)]
private theorem NH (P : Polynomial ℤ) (n : ℕ) (t : U ℕ) (hc : ∀ j, P.coeff j = if j < n + 1
 then (t.z j : ℤ) else 0) (p : ℕ → Bool) (hb : (W (n - 1) fun m => A7 (Li ((t.z (m + 1) : ℤ)
 ^ 2) ((t.z m : ℤ) * (t.z (m + 2) : ℤ))) (p (m + 1))) = true) (j : ℕ) (h1 : 1 ≤ j) (h2 : j + 1 ≤ n)
 : P.coeff j ^ 2 < P.coeff (j - 1) * P.coeff (j + 1) ↔ p j = true:=by
 rw[hc j,LM (by omega),hc (j-1),LM (by omega),hc (j+1),LM (by omega),
  ← Lj]
 have h:=A8 (zN hb (j-1) (by omega))
 rw[show j-1+1=j by omega,show j-1+2=j+1 by omega] at h;rw[h]
end
private def BY : U ℕ := .b (.b (.b (.b (.b (.l 140) (.l 1233200)) (.b (.l 11039295)
 (.l 1))) (.b (.b (.l 361800) (.l 9090)) (.l 13506906))) (.b (.b (.b (.l 11430) (.l 147677)) (.l
 15872865)) (.b (.b (.l 3025665) (.l 220)) (.l 5517741)))) (.b (.b (.b (.b (.l 1440) (.l 431799))
 (.l 16264930)) (.b (.b (.l 1508520) (.l 1572)) (.l 10325800))) (.b (.b (.b (.l 71550) (.l 34188))
 (.l 16960704)) (.b (.b (.l 6659340) (.l 15)) (.l 2735912))))
private def BX : U ℕ := .b (.b (.b (.b (.b (.l 56) (.l 12492548)) (.b (.l 24867708) (.l
 900))) (.b (.b (.l 393120) (.l 334596)) (.l 59795196))) (.b (.b (.b (.l 7812) (.l 2605012)) (.b
 (.l 49802916) (.l 18))) (.b (.b (.l 4838796) (.l 24036)) (.l 35785890)))) (.b (.b (.b (.b (.l 756)
 (.l 5672574)) (.b (.l 43233108) (.l 158))) (.b (.b (.l 2003400) (.l 93612)) (.l 54984384))) (.b
 (.b (.b (.l 62370) (.l 845343)) (.b (.l 63010890) (.l 1))) (.b (.b (.l 12677670) (.l 3735)) (.l
 21947811))))
private theorem NJ : L9 1136933941500 25 BY (MY Lk) = true := rfl
private theorem NI : L9 45885 28 BX (MY c) = true := rfl
private theorem Ey (j : ℕ) : (matherPolynomial Z v Dh).coeff j = if
 j < 25 then (BY.z j : ℤ) else 0 :=
 NL Dh 1136933941500 (by norm_num) (MY Lk) N4 25 (by omega) BY NJ
  j
private theorem Ev (j : ℕ) : (matherPolynomial Z v r).coeff j = if j
 < 28 then (BX.z j : ℤ) else 0 :=
 NL r 45885 (by norm_num) (MY c) N3 28 le_rfl BX NI j
private theorem F0 : ¬IsUnimodal (weylLength Z Dh) (matherPolynomial
 Z v Dh):=by
 rw[Dk];rintro ⟨m,_,hu,hd⟩
 by_cases hm:10≤m
 · have h:=hu 9 10 (by omega) hm;rw[Ey 9,Ey 10,
    show BY.z 9=16264930 from rfl,show BY.z 10=15872865 from rfl] at h
   norm_num at h
 · have h:=hd 10 11 (by omega) (by omega) (by omega);rw[Ey 10,
    Ey 11,show BY.z 10=15872865 from rfl,
    show BY.z 11=16960704 from rfl] at h;norm_num at h
private theorem Ew : HasPositiveCoeffs (weylLength Z Dh)
 (matherPolynomial Z v Dh):=by
 have hb:(W 25 fun j=>ble 1 (BY.z j))=true:=rfl
 rw[Dk];intro j hj;rw[Ey j,LM (by omega)]
 exact_mod_cast zL (zN hb j (by omega))
private theorem Ex (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ 24) : (matherPolynomial
 Z v Dh).coeff j ^ 2 < (matherPolynomial Z v Dh).coeff (j - 1) *
 (matherPolynomial Z v Dh).coeff (j + 1) ↔ j = 6 ∨ j = 10 ∨ j = 19:=by
 simpa only[Bool.or_eq_true,Nat.beq_eq,or_assoc] using NH _ 24 BY Ey
  (fun k=>beq k 6 || beq k 10 || beq k 19) rfl j hj1 hj2
private theorem Es : HasPositiveCoeffs (weylLength Z r)
 (matherPolynomial Z v r):=by
 have hb:(W 28 fun j=>ble 1 (BX.z j))=true:=rfl
 rw[Dg];intro j hj;rw[Ev j,LM (by omega)]
 exact_mod_cast zL (zN hb j (by omega))
private theorem Et : IsUnimodal (weylLength Z r) (matherPolynomial Z
 v r):=by
 have hb:(W 28 fun i=>W 28 fun j=>!(ble i j) || ((!(ble j 11) || ble
  (BX.z i) (BX.z j)) &&(!(ble 11 i) || ble (BX.z j)
  (BX.z i))))=true:=rfl
 rw[Dg];refine⟨11,by omega,fun i j hij hj=> ?_,fun i j hi hij hj=> ?_⟩<;>
  rw[Ev i,LM (by omega),Ev j,LM (by omega)]
 · have h:=zN (zN hb i (by omega)) j (by omega)
   rw[LF.2 hij] at h;simpa[Nat.ble_eq.mpr hj] using (zA h).1
 · have h:=zN (zN hb i (by omega)) j (by omega)
   rw[LF.2 hij] at h;simpa[Nat.ble_eq.mpr hi] using (zA h).2
private theorem Eu (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ 27) : (matherPolynomial
 Z v r).coeff j ^ 2 < (matherPolynomial Z v r).coeff (j - 1) *
 (matherPolynomial Z v r).coeff (j + 1) ↔ j = 6 ∨ j = 10 ∨ j = 17 ∨ j = 19 ∨ j = 23:=by
 simpa only[Bool.or_eq_true,Nat.beq_eq,or_assoc] using NH _ 27 BX Ev
  (fun k=>beq k 6 || beq k 10 || beq k 17 || beq k 19 || beq k 23) rfl j hj1
  hj2
private theorem Df (u : I.weylGroup) (hu : IsMinCosetRep Z
 v u) (hl : weylLength Z u = 27) : u = r:=by
 have hb:(W 56 fun k=>!(beq (Dn k) 27) || beq k 55)=true:=rfl
 rcases Ds u hu with ⟨k,rfl⟩
 rw[show k=55 from LB (by
  simpa[(Du k).2.1.symm.trans hl] using zN hb k.1 k.2)];rfl
end
/-- The `7 x 7` Cartan matrix of Bourbaki type `E_7`, with simple roots numbered `0..6`
corresponding to Bourbaki `a_1, ..., a_7` (`a_2` at index `1` branching from `a_4` at index `3`,
and the minuscule node `a_7` at index `6`). -/
def e7CartanMatrix : Fin 7 → Fin 7 → ℤ
  | 0, c => match c with | 0 => 2 | 1 => 0 | 2 => -1 | 3 => 0 | 4 => 0 | 5 => 0 | 6 => 0
  | 1, c => match c with | 0 => 0 | 1 => 2 | 2 => 0 | 3 => -1 | 4 => 0 | 5 => 0 | 6 => 0
  | 2, c => match c with | 0 => -1 | 1 => 0 | 2 => 2 | 3 => -1 | 4 => 0 | 5 => 0 | 6 => 0
  | 3, c => match c with | 0 => 0 | 1 => -1 | 2 => -1 | 3 => 2 | 4 => -1 | 5 => 0 | 6 => 0
  | 4, c => match c with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => -1 | 4 => 2 | 5 => -1 | 6 => 0
  | 5, c => match c with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => -1 | 5 => 2 | 6 => -1
  | 6, c => match c with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 0 | 5 => -1 | 6 => 2
/-- The exact `25` coefficients `a_0, ..., a_{24}` of the Mather polynomial
`M_{w_{52}}(x) = sum_{j=0}^{24} a_j x^j` of the unique length-`24` singular Schubert variety
in the `27`-dimensional minuscule Freudenthal variety `E_7/P_7`, exhibiting the strict interior
valley `a_9 = 16264930 > a_{10} = 15872865 < a_{11} = 16960704`. -/
def e7W52MatherCoeff (j : Fin 25) : ℕ :=
  match j.1 with
  | 0 => 140
  | 1 => 1440
  | 2 => 11430
  | 3 => 71550
  | 4 => 361800
  | 5 => 1508520
  | 6 => 3025665
  | 7 => 6659340
  | 8 => 11039295
  | 9 => 16264930
  | 10 => 15872865
  | 11 => 16960704
  | 12 => 13506906
  | 13 => 10325800
  | 14 => 5517741
  | 15 => 2735912
  | 16 => 1233200
  | 17 => 431799
  | 18 => 147677
  | 19 => 34188
  | 20 => 9090
  | 21 => 1572
  | 22 => 220
  | 23 => 15
  | 24 => 1
  | _ => 0
/-- The exact `28` coefficients `a_0, ..., a_{27}` of the Mather polynomial
`M_{w_0}(x) = sum_{j=0}^{27} a_j x^j` of the smooth `27`-dimensional minuscule Freudenthal
variety `E_7/P_7`, unimodal with unique peak `a_{11} = 63010890` and non-log-concave at the exact
five internal degrees `{6, 10, 17, 19, 23}`. -/
def e7W0MatherCoeff (j : Fin 28) : ℕ :=
  match j.1 with
  | 0 => 56
  | 1 => 756
  | 2 => 7812
  | 3 => 62370
  | 4 => 393120
  | 5 => 2003400
  | 6 => 4838796
  | 7 => 12677670
  | 8 => 24867708
  | 9 => 43233108
  | 10 => 49802916
  | 11 => 63010890
  | 12 => 59795196
  | 13 => 54984384
  | 14 => 35785890
  | 15 => 21947811
  | 16 => 12492548
  | 17 => 5672574
  | 18 => 2605012
  | 19 => 845343
  | 20 => 334596
  | 21 => 93612
  | 22 => 24036
  | 23 => 3735
  | 24 => 900
  | 25 => 158
  | 26 => 18
  | 27 => 1
  | _ => 0
/-- Complete exact Mather-polynomial theorem on the `27`-dimensional minuscule Freudenthal variety
`E_7/P_7`: there exists a finite crystallographic reduced irreducible `E_7` root system over `Q`
with base `b`, minuscule node `p` (Bourbaki `a_7`), and `|W(E_7)^{P_7}| = 56` minimal coset
representatives such that:
1. the unique `w_{52} in W(E_7)^{P_7}` of Coxeter length `24` has Mather polynomial with exact
   coefficients `e7W52MatherCoeff` (all `25` strictly positive), strict interior valley
   `a_9 = 16264930 > a_{10} = 15872865 < a_{11} = 16960704`, fails unimodality, and fails
   log-concavity at the exact three internal degrees `{6, 10, 19}`;
2. the unique `w_0 in W(E_7)^{P_7}` of Coxeter length `27` (the smooth ambient `E_7/P_7`) has
   Mather polynomial with exact coefficients `e7W0MatherCoeff` (all `28` strictly positive), is
   unimodal with peak at degree `11` (`a_{11} = 63010890`), and fails log-concavity at the exact
   five internal degrees `{6, 10, 17, 19, 23}`. -/
theorem exists_e7_freudenthal_counterexample :
    ∃ (P : RootPairing (Fin 126) ℚ (Fin 7 → ℚ) (Fin 7 → ℚ))
      (_ : P.IsRootSystem) (_ : P.IsCrystallographic) (_ : P.IsReduced) (_ : P.IsIrreducible)
      (b : P.Base) (e : Fin 7 ≃ b.support) (w52 w0 : P.weylGroup),
      (∀ a c : Fin 7, P.pairing (e a).1 (e c).1 = (e7CartanMatrix a c : ℚ)) ∧
      IsCominuscule b (e 6) ∧
      Nat.card { u : P.weylGroup // IsMinCosetRep b (e 6) u } = 56 ∧
      IsMinCosetRep b (e 6) w52 ∧ weylLength b w52 = 24 ∧
      (∀ u : P.weylGroup, IsMinCosetRep b (e 6) u → weylLength b u = 24 → u = w52) ∧
      (∀ j : Fin 25, (matherPolynomial b (e 6) w52).coeff j.1 = (e7W52MatherCoeff j : ℤ)) ∧
      (matherPolynomial b (e 6) w52).natDegree = 24 ∧
      HasPositiveCoeffs 24 (matherPolynomial b (e 6) w52) ∧
      ¬ IsUnimodal 24 (matherPolynomial b (e 6) w52) ∧
      (∀ j : ℕ, 1 ≤ j → j + 1 ≤ 24 →
        ((matherPolynomial b (e 6) w52).coeff j ^ 2 <
          (matherPolynomial b (e 6) w52).coeff (j - 1) *
            (matherPolynomial b (e 6) w52).coeff (j + 1) ↔
          j = 6 ∨ j = 10 ∨ j = 19)) ∧
      ¬ IsLogConcave 24 (matherPolynomial b (e 6) w52) ∧
      IsMinCosetRep b (e 6) w0 ∧ weylLength b w0 = 27 ∧
      (∀ u : P.weylGroup, IsMinCosetRep b (e 6) u → weylLength b u = 27 → u = w0) ∧
      (∀ j : Fin 28, (matherPolynomial b (e 6) w0).coeff j.1 = (e7W0MatherCoeff j : ℤ)) ∧
      (matherPolynomial b (e 6) w0).natDegree = 27 ∧
      HasPositiveCoeffs 27 (matherPolynomial b (e 6) w0) ∧
      IsUnimodal 27 (matherPolynomial b (e 6) w0) ∧
      (∀ j : ℕ, 1 ≤ j → j + 1 ≤ 27 →
        ((matherPolynomial b (e 6) w0).coeff j ^ 2 <
          (matherPolynomial b (e 6) w0).coeff (j - 1) *
            (matherPolynomial b (e 6) w0).coeff (j + 1) ↔
          j = 6 ∨ j = 10 ∨ j = 17 ∨ j = 19 ∨ j = 23)) ∧
      ¬ IsLogConcave 27 (matherPolynomial b (e 6) w0) := by
  have he_inj : Function.Injective Da := fun a c h =>
    Fin.ext (congrArg (fun x : Z.support => x.1.1) h)
  have he_surj : Function.Surjective Da := fun j => by
    rcases Finset.mem_map.mp j.2 with ⟨s, _, hs⟩; change G s = j.1 at hs
    exact ⟨s, Subtype.ext hs⟩
  let e : Fin 7 ≃ Z.support := Equiv.ofBijective Da ⟨he_inj, he_surj⟩
  have he6 : e 6 = v := rfl
  refine ⟨I, e7IsRootSystem, e7IsCrystallographic, e7IsReduced, e7IsIrreducible,
    Z, e, Dh, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro a c
    have hbc : W 7 (fun a => W 7 (fun c =>
        !(Nat.ble (a + 1) 7 && Nat.ble (c + 1) 7) ||
        LV (Ap a c) (if h : a < 7 ∧ c < 7 then e7CartanMatrix ⟨a, h.1⟩ ⟨c, h.2⟩ else 0))) =
      true := rfl
    have h := A4 (A4 hbc a.1 a.2) c.1 c.2
    simp only [Nat.ble_eq.mpr a.2, Nat.ble_eq.mpr c.2, Bool.and_self, Bool.not_true,
      Bool.false_or, LW, dif_pos (And.intro a.2 c.2)] at h
    exact (DY a c).trans (congrArg (Int.cast (R := ℚ)) h)
  · exact EA
  · let eq56 : Fin 56 ≃ { u : I.weylGroup // IsMinCosetRep Z v u } :=
      Equiv.ofBijective (fun k => ⟨Dm k, (Du k).1⟩)
        ⟨fun a c h => Dt (congrArg Subtype.val h),
         fun ⟨u, hu⟩ => by rcases Ds u hu with ⟨k, rfl⟩; exact ⟨k, rfl⟩⟩
    rw [he6, Nat.card_congr eq56.symm, Nat.card_fin]
  · exact Di
  · exact Dk
  · exact Dj
  · intro j; rw [he6, Ey j.1, if_pos j.2]; congr 1
    have hb : W 25 (fun k => Nat.beq (BY.z k)
        (if h : k < 25 then e7W52MatherCoeff ⟨k, h⟩ else 0)) = true := rfl
    have h := Nat.beq_eq.mp (A4 hb j.1 j.2); rwa [dif_pos j.2] at h
  · rw [he6]; refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
        rw [Ey n, if_neg (by omega)]) ?_
    rw [Ey 24, if_pos (by omega), show BY.z 24 = 1 from rfl]
    norm_num
  · simpa only [he6, Dk] using Ew
  · simpa only [he6, Dk] using F0
  · exact Ex
  · intro hlc; have h10 := hlc 10 (by omega) (by omega)
    have hlt := (Ex 10 (by omega) (by omega)).mpr (Or.inr (Or.inl rfl))
    rw [he6] at h10; omega
  · exact De
  · exact Dg
  · exact Df
  · intro j; rw [he6, Ev j.1, if_pos j.2]; congr 1
    have hb : W 28 (fun k => Nat.beq (BX.z k)
        (if h : k < 28 then e7W0MatherCoeff ⟨k, h⟩ else 0)) = true := rfl
    have h := Nat.beq_eq.mp (A4 hb j.1 j.2); rwa [dif_pos j.2] at h
  · rw [he6]; refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
        rw [Ev n, if_neg (by omega)]) ?_
    rw [Ev 27, if_pos (by omega), show BX.z 27 = 1 from rfl]
    norm_num
  · simpa only [he6, Dg] using Es
  · simpa only [he6, Dg] using Et
  · exact Eu
  · intro hlc; have h6 := hlc 6 (by omega) (by omega)
    have hlt := (Eu 6 (by omega) (by omega)).mpr (Or.inl rfl)
    rw [he6] at h6; omega
/-- Negative resolution of Conjecture 9.9(a) (published Conjecture 8.9(a)) of Leonardo C. Mihalcea
and Rahul Singh (`arXiv:2006.04842`): it is not the case that for every finite crystallographic
reduced irreducible root system, cominuscule simple root `p`, and minimal parabolic coset
representative `w in W^{P}`, the Schubert Mather polynomial `M_w(x)` is unimodal. -/
theorem not_mihalceaSinghUnimodalityConjecture :
    ¬ MihalceaSinghUnimodalityConjecture := by
  intro hconj
  exact F0
    (hconj (Fin 126) (Fin 7 → ℚ) (Fin 7 → ℚ) I Z v
      EA Dh Di).2
section
/-- The smooth quadric tangent Chern coefficient `q(N, k) = [h^k] (1 + h)^N / (1 + 2 h)`,
defined recursively by `q(N, 0) = 1` and `q(N, k + 1) = C(N, k + 1) - 2 q(N, k)`. -/
def quadricChernCoeff : ℕ → ℕ → ℤ
  | _, 0 => 1
  | N, k + 1 => (N.choose (k + 1) : ℤ) - 2 * quadricChernCoeff N k
/-- Closed alternating binomial sum `q(N, k) = sum_{i = 0}^k (-2)^i C(N, k - i)` for the
quadric tangent Chern coefficients. -/
theorem quadricChernCoeff_eq_alternating_sum (N k : ℕ) : quadricChernCoeff N k =
    ∑ i ∈ Finset.range (k + 1), (-2 : ℤ) ^ i * (N.choose (k - i) : ℤ) := by
  induction k with
  | zero => simp[quadricChernCoeff]
  | succ _ h => rw[Finset.sum_range_succ',quadricChernCoeff,h,Finset.mul_sum,MS,
      MP,← Finset.sum_neg_distrib];simp[MT,MI]
/-- Pascal recurrence `q(N + 1, k + 1) = q(N, k + 1) + q(N, k)` for the quadric tangent Chern
coefficients. -/
theorem quadricChernCoeff_pascal (N k : ℕ) :
    quadricChernCoeff (N + 1) (k + 1) = quadricChernCoeff N (k + 1) + quadricChernCoeff N k := by
  induction k with
  | zero => simp[quadricChernCoeff,Nat.choose_succ_succ];ring
  | succ _ h => rw[quadricChernCoeff,Nat.choose_succ_succ,Nat.cast_add,h]
                simp[quadricChernCoeff];ring
section
open Nat
/-- Boundary evaluations `q(N, N - 2) = floor(N / 2)` and `q(N, N - 1) = N mod 2`, strict
positivity on `0 <= k <= N - 2`, internal log-concavity, and strict increase up to the mode
followed by weak decrease for `quadricChernCoeff`. -/
theorem quadricChernCoeff_pos_and_logConcave :
    (∀ N : ℕ, 3 ≤ N → quadricChernCoeff N (N - 2) = ((N / 2 : ℕ) : ℤ) ∧
      quadricChernCoeff N (N - 1) = ((N % 2 : ℕ) : ℤ)) ∧
    (∀ N k : ℕ, 3 ≤ N → k ≤ N - 2 → 0 < quadricChernCoeff N k) ∧
    (∀ N k : ℕ, 3 ≤ N → 1 ≤ k → k + 1 ≤ N - 2 →
      quadricChernCoeff N (k - 1) * quadricChernCoeff N (k + 1) ≤ quadricChernCoeff N k ^ 2) ∧
    (∀ N k : ℕ, 4 ≤ N → 2 * k + 3 ≤ N → quadricChernCoeff N k < quadricChernCoeff N (k + 1)) ∧
    (∀ N k : ℕ, 3 ≤ N → N ≤ 2 * k + 2 → k + 3 ≤ N →
      quadricChernCoeff N (k + 1) ≤ quadricChernCoeff N k) := by
  let q:=quadricChernCoeff
  have a (N k):q (N+1) (k+1)=q N (k+1)+q N k:=quadricChernCoeff_pascal N k
  have b (m):q (m+3) m=↑((m+3)/2*((m+2)/2))∧q (m+3) (m+1)=↑((m+3)/2) ∧
      q (m+3) (m+2)=↑((m+3)%2):= by
    induction m with
    | zero => exact⟨rfl,rfl,rfl⟩
    | succ m i =>
      have u:q (m+4) (m+2)=↑((m+4)/2):= by rw[a,i.2.1,i.2.2];omega
      exact⟨by rw[a,i.2.1,i.1,← cast_add,MP,← mul_succ,MJ];congr 2;omega,u,
        by change ↑((m+4).choose (m+3))-2*q _ _=_;rw[choose_succ_self_right,u];omega⟩
  have p (m):∀ k≤m+1,0<q (m+3) k:= by
    induction m with
    | zero => rintro (_ | _ | _) _<;>[exact one_pos;exact one_pos;omega]
    | succ m i => rintro (_ | k) h;· exact one_pos
                  rcases eq_or_lt_of_le (h:k+1≤_) with e | _
                  · rw[e,(b (m+1)).2.1];omega
                  · rw[a];exact add_pos (i _ (by omega)) (i _ (by omega))
  have l (m):∀ k≤m,q (m+3) k*q (m+3) (k+2)≤q (m+3) (k+1)^2:= by
    induction m with
    | zero => rintro (_ | _) _<;>[exact le_rfl;omega]
    | succ m i =>
      let f:=q (m+3);rintro (_ | k) h
      · have u:=i 0 m.zero_le;simp only[a (m+3),show ∀ N,q N 0=1 from fun _=>rfl] at u ⊢
        linarith [p m 1 m.succ_pos,sq_nonneg (f 1)]
      · rcases eq_or_lt_of_le h with e | _
        · cases e;rcases b (m+1) with ⟨w,u,v⟩;rw[w,u,v,sq];norm_cast;rw[MI]
          exact Nat.mul_le_mul_left _ (by
            rcases (m+4).mod_two_eq_zero_or_one with r | r<;>[simp[r];(simp[r];omega)])
        · have u:=i (k+1) (by omega);have v:=i k (by omega)
          have :0≤ f (k+1)*f (k+2)-f k*f (k+3):=nonneg_of_mul_nonneg_left
            (by linarith [mul_nonneg (p m k (by omega)).le (sub_nonneg.mpr u),
              mul_nonneg (p m (k+2) (by omega)).le (sub_nonneg.mpr v)]) (p m (k+1) (by omega))
          simp only[a (m+3),sq] at u v ⊢;linarith
  have c (k):2*q (2*k+5) (k+1)=q (2*k+5) (k+2)+q (2*k+5) (k+3):= by
    simp only[q,quadricChernCoeff,choose_symm_of_eq_add (by omega:2*k+5=k+3+(k+2))]
    ring
  have R (m):∀ k≤m+1,m≤2*k+1→q (m+5) (k+3)<q (m+5) (k+2):= by
    induction m with
    | zero => intro k _ _;interval_cases k<;>norm_num[q,quadricChernCoeff,choose]
    | succ m i =>
      intro k h _;rcases eq_or_lt_of_le h with rfl | _
      · rw[(b (m+3)).2.2,(b (m+3)).2.1];omega
      rcases eq_or_lt_of_le (by omega:m≤2*k) with rfl | _
      · linarith [a (2*k+5) (k+2),a (2*k+5) (k+1),c k,i k (by omega) (by omega)]
      rcases k with _ | k;· omega
      linarith [a (m+5) (k+3),a (m+5) (k+2),i (k+1) (by omega) (by omega),
        i k (by omega) (by omega)]
  have L (m):∀ k,2*k≤m+1→q (m+4) k<q (m+4) (k+1):= by
    induction m with
    | zero => rintro (_ | _) _<;>[exact one_lt_two;omega]
    | succ m i =>
      rintro (_ | k) h;· simp[q,quadricChernCoeff];omega
      rcases eq_or_lt_of_le h with _ | _
      · cases (by omega:m=2*k);linarith [c k,R (2*k) k (by omega) (by omega)]
      linarith [a (m+4) (k+1),a (m+4) k,i (k+1) (by omega),i k (by omega)]
  exact⟨fun | m+3,_=>(b m).2,fun | m+3,k,_,_=>p m k (by omega),
    fun | m+3,k+1,_,_,_=>l m k (by omega),fun | m+4,k,_,_=>L m k (by omega),
    fun N k _ _ _=>match N,k with
      | 4,1 => le_rfl | m+5,k+2=>(R m k (by omega) (by omega)).le
      | 3,_ | 4,0 | _+5,0 | _+5,1 => by omega⟩
/-- Strict failure of factor-`2` log-concavity at the middle degree of odd quadrics
(`q(2 n + 1, n - 1)^2 < 2 q(2 n + 1, n) q(2 n + 1, n - 2)` for `n >= 3`) and even quadrics
(`q(2 n, n - 2)^2 < 2 q(2 n, n - 1) q(2 n, n - 3)` for `n >= 4`). -/
theorem quadricChernCoeff_logConcave_failure :
    (∀ n : ℕ, 3 ≤ n → quadricChernCoeff (2 * n + 1) (n - 1) ^ 2 <
      2 * (quadricChernCoeff (2 * n + 1) n * quadricChernCoeff (2 * n + 1) (n - 2))) ∧
    (∀ n : ℕ, 4 ≤ n → quadricChernCoeff (2 * n) (n - 2) ^ 2 <
      2 * (quadricChernCoeff (2 * n) (n - 1) * quadricChernCoeff (2 * n) (n - 3))) := by
  rcases quadricChernCoeff_pos_and_logConcave with ⟨_,p,l,L,_⟩
  have g {N r} (_ :2*r+7≤N) (_ :N≤3*r+4):quadricChernCoeff N (r+2)^2 <
      2*(quadricChernCoeff N (r+3)*quadricChernCoeff N (r+1)):= by
    let f:=quadricChernCoeff N;have w:=(p N (r+2) (by omega) (by omega)).le
    rw[sq,mul_left_comm];refine mul_lt_mul'' (L N _ (by omega) (by omega)) (not_le.mp fun _=>
      ?_) w w;have c:=l N (r+1) (by omega) (by omega) (by omega);rw[Nat.add_sub_cancel,sq]
      at c;have u:0≤ f (r+2)-2*f (r+1):= by linarith
    have :0≤ f (r+1)-2*f r:=nonneg_of_mul_nonneg_left
      (by linarith [mul_nonneg (p N r (by omega) (by omega)).le u])
      (p N (r+1) (by omega) (by omega))
    have e:=Nat.mul_le_mul_right (r+2) (Int.ofNat_le.mp (by
      have :f (r+1)=↑(N.choose (r+1))-2*f r:=rfl
      have :f (r+2)=↑(N.choose (r+2))-2*f (r+1):=rfl;push_cast;linarith) :
      2*N.choose (r+1)≤_)
    rw[choose_succ_right_eq,MI,mul_left_comm] at e
    have :=Nat.le_of_mul_le_mul_left e (choose_pos (by omega));omega
  exact⟨fun | k+6,_=>g (r:=k+3) (by omega) (by omega)
             | 3,_ | 4,_ | 5,_ => by norm_num[quadricChernCoeff,choose],
    fun | k+8,_=>g (r:=k+4) (by omega) (by omega)
        | 4,_ | 5,_ | 6,_ | 7,_ => by norm_num[quadricChernCoeff,choose]⟩
end
section
open Equiv Finset Finsupp LinearMap RootPairing
variable {n : ℕ}
private def IX (n : ℕ) := ker (∑ i, (proj i : (Fin (n + 1) → ℚ) →ₗ[ℚ] ℚ))
private def Ib (a b k : Fin (n + 1)) : ℚ := (if k = a then 1 else 0) - if k = b then 1 else 0
private theorem Iq (a b : Fin (n + 1)) : Ib a b ∈ IX n := by simp [Ib, IX]
private def Ic (a b : Fin (n + 1)) : IX n := ⟨Ib a b, Iq a b⟩
private def Ie (k : Fin (n + 1)) := (proj k).comp (IX n).subtype
private def IN (n : ℕ) : IX n →ₗ[ℚ] IX n →ₗ[ℚ] ℚ := ∑ i, (Ie i).smulRight (Ie i)
private theorem Iu (x y) : IN n x y = IN n y x := by simp [IN, Ie, MJ]
private theorem Iv (x : IX n) (a b) : IN n x (Ic a b) = x.1 a - x.1 b:=by
 simp[IN,Ie,Ic,Ib,mul_sub]
private theorem Ij (x : IX n) (h : IN n x = 0) : x = 0:=by
 ext k;exact sq_eq_zero_iff.1 ((sum_eq_zero_iff_of_nonneg fun _ _=>sq_nonneg _).mp
  (by simpa[IN,Ie,sq] using LS (· x) h) k (mem_univ k))
private instance s5a_g : (IN n).IsPerfPair :=
 have i := (injective_iff_map_eq_zero _).mpr Ij
 have b := And.intro i ((injective_iff_surjective_of_finrank_eq_finrank
  Subspace.dual_finrank_eq.symm).mp i)
 ⟨b, (ext₂ fun _ _ => Iu .. : (IN n).flip = _) ▸ b⟩
private def Il (σ : Perm (Fin (n + 1))) := (σ.prodCongr σ).subtypeEquiv (p:=fun x=>x.1≠x.2)
 (q:=fun x=>x.1≠x.2) fun _=>σ.injective.ne_iff.symm
private theorem Ig : Injective fun i : {x : Fin (n + 1) × Fin (n + 1) // x.1 ≠ x.2} =>
 Ic i.1.1 i.1.2:=by
 intro i j h;have :=i.2;have :=j.2;have e:=LS (IN n · (Ic i.1.1 i.1.2)) h
 rw[Iv,Iv] at e;dsimp[Ic,Ib] at e
 ext1;ext<;>split_ifs at e<;>simp_all<;>linarith
private theorem IM (i : {x : Fin (n + 1) × Fin (n + 1) // x.1 ≠ x.2}) : IN n (Ic i.1.1
 i.1.2) (Ic i.1.1 i.1.2) = 2:=by rw[Iv];simp[Ic,Ib,i.2,i.2.symm];norm_num
private theorem Ik (i j : {x : Fin (n + 1) × Fin (n + 1) // x.1 ≠ x.2}) : Ic j.1.1 j.1.2 -
 IN n (Ic j.1.1 j.1.2) (Ic i.1.1 i.1.2) • Ic i.1.1 i.1.2 = Ic (swap i.1.1 i.1.2
 j.1.1) (swap i.1.1 i.1.2 j.1.2):=by
 let s:=swap i.1.1 i.1.2;ext k
 have v (u:_→ℚ):u k-Ib i.1.1 i.1.2 k*(u i.1.1-u i.1.2)=u (s k):= by
  simp only[s,Ib,swap_apply_def];split_ifs<;>simp_all
 have q {c}:k=s c↔s k=c:=⟨(· ▸ swap_apply_self ..),(· ▸ (swap_apply_self ..).symm)⟩
 rw[Iv];simpa[s,Ic,Ib,q,MJ] using v (Ib j.1.1 j.1.2)
private def IV (n : ℕ) : RootPairing {x : Fin (n + 1) × Fin (n + 1) // x.1 ≠ x.2} ℚ (IX n)
 (IX n) :=
 { toLinearMap := IN n, root := ⟨_, Ig⟩, coroot := ⟨_, Ig⟩, root_coroot_two := IM,
   reflectionPerm:=fun i=>Il (swap i.1.1 i.1.2),reflectionPerm_root:=Ik,
   reflectionPerm_coroot:=fun i j=>Iu (Ic ..) _ ▸ Ik i j }
private theorem Ia (i j) : (IV n).pairing i j ∈ (algebraMap ℤ ℚ).range:=by
 change IN n _ (Ic ..)∈_;rw[Iv]
 have m (p:Prop) [Decidable p]:(if p then (1:ℚ) else 0)∈(algebraMap ℤ ℚ).range:= by
  split_ifs<;>simp
 exact sub_mem (sub_mem (m _) (m _)) (sub_mem (m _) (m _))
private instance s5a_C : (IV n).IsCrystallographic := ⟨Ia⟩
private theorem Ir (i j) (h : ¬LinearIndependent ℚ ![(IV n).root i, (IV n).root j]) :
 (IV n).root i = (IV n).root j ∨ (IV n).root i = -(IV n).root j:=by
 let P:=IV n;have s:P.pairing j i=P.pairing i j:=Iu ..
 have c:=P.coxeterWeight_eq_four_iff_not_linearIndependent.mpr h
 exact(mul_self_eq_mul_self_iff.1 (by rw[coxeterWeight,s] at c;linarith :
  P.pairing i j*_=2*2)).imp (fun e=>LS _ ((P.pairing_two_two_iff ..).mp ⟨e,s.trans e⟩)) fun
   e=>(P.pairing_neg_two_neg_two_iff ..).mp ⟨e,s.trans e⟩
private instance s5a_D : (IV n).IsReduced := ⟨Ir⟩
private def Ih (k : Fin n) : {x : Fin (n + 1) × Fin (n + 1) // x.1 ≠ x.2}:=
 ⟨(k.castSucc,k.succ),k.castSucc_lt_succ.ne⟩
private def If (k : Fin n) : IX n →ₗ[ℚ] ℚ := ∑ r with r ≤ k.castSucc, Ie r
private theorem In (k j : Fin n) : If k (Ic j.castSucc j.succ) = if j = k then 1 else
 0:=by
 have :=j.2;have :=k.2;rw[If,LinearMap.sum_apply]
 change ∑ r with r≤k.castSucc,((if r=j.castSucc then (1:ℚ) else 0) -
  if r=j.succ then 1 else 0)=_
 rw[Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
 simp only[LK,mem_univ,true_and,Fin.le_iff_val_le_val,Fin.val_castSucc,
  Fin.val_succ,LC];split_ifs<;>norm_num<;>omega
private theorem Ii : LinearIndepOn ℚ (IV n).root (SetLike.coe (univ.image Ih)):=by
 rw[coe_image,coe_univ,Set.image_univ,
  linearIndepOn_range_iff fun _ _ e=>Fin.castSucc_inj.mp (LS (·.1.1) e)]
 exact Fintype.linearIndependent_iff.2 fun _ h k=>by
  simpa[IV,Ih,In] using LS (If k) h
private theorem IU (i) :
 let K := AddSubmonoid.closure ((IV n).root '' SetLike.coe (univ.image Ih))
 (IV n).root i ∈ K ∨ -(IV n).root i ∈ K:=by
 intro K;have c (a:Fin (n+1)):∀ t,a.1≤t→∀ h,Ic a ⟨t,h⟩∈K:=Nat.le_induction
  (fun _=>(show Ic a a=0 by ext;simp[Ic,Ib]) ▸ zero_mem K) fun t _ m h=>
   (show Ic a ⟨t+1,h⟩=Ic a ⟨t,by omega⟩+Ic ⟨t,by omega⟩ ⟨t+1,h⟩ by
    ext;simp[Ic,Ib]) ▸ add_mem (m _) (AddSubmonoid.subset_closure
     ⟨Ih ⟨t,by omega⟩,by simp,rfl⟩)
 exact(lt_or_gt_of_ne i.2).imp (fun h=>c _ _ h.le _) fun h=>
  (show -(IV n).root i=Ic i.1.2 i.1.1 by ext;simp[IV,Ic,Ib]) ▸ c _ _ h.le _
private def IZ (n : ℕ) : (IV n).Base := ⟨univ.image Ih, Ii, Ii, IU, IU⟩
private def Ip (k : Fin n) : (IZ n).support := ⟨Ih k, mem_image_of_mem _ (mem_univ k)⟩
private theorem Io : Bijective (Ip (n := n)) :=
 ⟨fun _ _ h => Fin.castSucc_inj.mp (LS (·.1.1.1) h),
  fun u => let ⟨k, _, e⟩ := mem_image.mp u.2; ⟨k, LD e⟩⟩
private def It (k : Fin n) : {x : Fin (n + 1) × Fin (n + 1) // x.1 ≠ x.2}:=
 ⟨(0,k.succ),k.succ_pos.ne⟩
private def Is (n : ℕ) : ℕ → (IV n).weylGroup
 | 0 => 1
 | d+1 => if h:d<n then ofIdx (IV n) (Ih ⟨d,h⟩)*Is n d else Is n d
private def IT : ∀ m, m ≤ n → List (Fin n)
 | 0, _ => []
 | m+1,h => ⟨m,h⟩ :: IT m (le_of_lt h)
private def IQ (b : (IV n).Base) : ∀ m, m ≤ n → End ℚ ((IV
 n).weylGroup →₀ ℚ)
 | 0, _ => 1
 | m+1,h => (1+KD b (Ie 0-Ie (Fin.succ ⟨m,h⟩)))*IQ b m (le_of_lt h)
private def IR {α : Type} (w : ℕ → α) (k t : ℕ) : α →₀ ℚ:=
 ∑ j∈range (k+1),single (w j) (t.choose (k-j):ℚ)
private theorem IP (hn : 1 ≤ n) :
   let b := IZ n; let w := Is n; let p := Ip ⟨0, hn⟩; let W := ofIdx (IV n)
   Submodule.span ℚ (Set.range (IV n).root) = ⊤ ∧ IsCominuscule b p ∧
   (∀ u, IsMinCosetRep b p u ↔ ∃ d ≤ n, u = w d) ∧ (∀ {d}, d ≤ n → weylLength b (w d) = d) ∧
   (∀ {d i}, d ≤ n → (i ∈ inversionSet b (w d) ↔ ∃ k : Fin n, k.1 < d ∧ It k = i)) ∧
   (∀ {d β}, d ≤ n → β ∈ AF b (w d) → ∃ k : Fin n, k.1 < d ∧ It k = β) ∧
   (∀ {m} (h : m < n), w (m + 1) * W (It ⟨m, h⟩) = w m ∧It ⟨m, h⟩ ∈ AF b (w (m + 1)))
    ∧
   ∀ {r} {k j : Fin n}, r ≤ n → k.1 + 1 = j.1 → j.1 < r →
     ¬b.IsPos ((w r * W (It k)).1.indexEquiv (Ih j)):=by
 intro b w p W
 have sp:Submodule.span ℚ (Set.range (IV n).root)=⊤:=eq_top_iff.2 fun y _=>
   (show y=∑ i,y.1 i•Ic i 0 by ext;simp[Ic,Ib,AddSubmonoidClass.coe_finsetSum,
     mul_sub,show ∑ i,y.1 i=0 by simpa[IX] using y.2]) ▸ sum_mem fun i _=>
       if h:i=0 then by simp[h,show Ic (n:=n) 0 0=0 by ext;simp[Ic,Ib]]
       else Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(i,0),h⟩,rfl⟩)
 have rp (i k):b.toWeightBasisInt.repr ((IV n).rootSpanMem ℤ i) (Ip k) =
     (if i.1.1≤k.castSucc then 1 else 0)-if i.1.2≤k.castSucc then 1 else 0:=
   Int.cast_injective (α:=ℚ) (by
     have e:=LS (If k ∘ (·.1)) (b.toWeightBasisInt.sum_repr ((IV n).rootSpanMem ℤ i))
     simp only[Function.comp_apply,AddSubmonoidClass.coe_finsetSum,MA,val_smul,map_zsmul,
      Base.coe_toWeightBasisInt_apply] at e
     rw[← (ofBijective _ Io).sum_comp,Finset.sum_eq_single k
       (fun _ _ h=>by simp[ofBijective,Ip,IV,Ih,In,h]) (by simp)] at e
     simpa[ofBijective,Ip,IV,Ih,In,If,Ie,Ic,Ib,Finset.sum_sub_distrib] using e)
 have ps (i):b.IsPos i↔i.1.1< i.1.2:=(Hw b i).trans
   ⟨fun h=>lt_of_le_of_ne (not_lt.mp fun g=>by
     simpa[rp,Fin.le_def,not_le.mpr g] using h (Ip ⟨i.1.2,by have :=i.1.1.2;omega⟩)) i.2,
     fun h u=>by obtain ⟨k,rfl⟩:=Io.2 u;rw[rp];split_ifs<;>omega⟩
 have ni (i):I6 (IV n) i=⟨i.1.swap,i.2.symm⟩:=(IV n).root.injective
   ((IL i).trans (by ext;simp[IV,Ic,Ib]))
 let c (d k):=if k=0 then d else if k≤d then k-1 else k
 let ac (u:(IV n).weylGroup) (f:ℕ→ℕ):=∀ i,(u.1.indexEquiv i).1.1.1=f i.1.1
 have a2 {u f} (h:ac u f) (i):(u.1.indexEquiv i).1.2.1=f i.1.2:= by
   have :=h (I6 (IV n) i);rwa [KX,ni,ni] at this
 have wx {u v f} (x:ac u f) (y:ac v f):u=v:=LD (RootPairing.Equiv.weightHom_injective _
  (LinearEquiv.toLinearMap_injective
     (ext_on sp fun _ ⟨i,e⟩=>
     e ▸ by simpa[Hom.root_weightMap_apply] using LS (IV n).root (LD (Prod.ext
       (LB ((x i).trans (y i).symm)) (LB ((a2 x i).trans (a2 y i).symm)))))))
 have wi {d} (h:d≤n):ac (w d) (c d):= by
   induction d with
   | zero => intro i;change i.1.1.1=_;dsimp[c];split_ifs<;>omega
   | succ d m =>
     intro i;rw[show w (d+1)=_ from dif_pos h];have q:=m (le_of_lt h) i
     change (swap (⟨d,by omega⟩:Fin (n+1)) ⟨d+1,by omega⟩ ((w d).1.indexEquiv i).1.1).1=_
     rw[swap_apply_def];split_ifs<;>simp only[LC,q,c] at *<;>
       split_ifs at *<;>omega
 have mr (u):IsMinCosetRep b p u↔∃ d≤n,u=w d:=
   ⟨fun hu=>by
     obtain ⟨σ,hσ⟩:∃ σ,∀ i,u.1.indexEquiv i=Il σ i:=weylGroup.induction _
       (fun i=>⟨swap i.1.1 i.1.2,fun _=>rfl⟩) ⟨1,fun _=>rfl⟩ (fun x _ _ _ ⟨σ,f⟩ ⟨τ,g⟩=>
         ⟨σ*τ,fun i=>(LS x.indexEquiv (g i)).trans (f _)⟩) u.2
     have st {t} (h:t+1<n):σ (Fin.succ ⟨t,by omega⟩)<σ (Fin.succ ⟨t+1,h⟩):=
       (ps _).mp (hσ _ ▸ hu (Ip ⟨t+1,h⟩) fun e=>
         t.succ_ne_zero (LS Fin.val (Io.1 e)))
     have er:=(StrictMono.range_inj (fun x y l=>Nat.le_induction
       (P:=fun t _=>∀ h,σ x.succ<σ (Fin.succ ⟨t,h⟩)) st
       (fun _ _ i h=>(i _).trans (st h)) y l y.2:StrictMono (σ ∘ Fin.succ))
       (σ 0).strictMono_succAbove).mp (Set.ext fun y=>by
         simp only[Set.mem_range,Fin.exists_succAbove_eq_iff,ne_eq,← σ.eq_symm_apply]
         exact⟨fun ⟨k,e⟩=>mt σ.symm_apply_eq.mpr (e ▸ k.succ_ne_zero),fun h=>⟨(σ.symm y).pred (mt
          σ.symm_apply_eq.mp h),Fin.succ_pred ..⟩⟩)
     exact⟨σ 0,by omega,wx (fun i=>by
       rw[hσ];change (σ i.1.1).1=_;exact Fin.cases rfl (fun k=>by
         simpa[Fin.succAbove,Fin.lt_def,apply_ite Fin.val,c] using
           LS Fin.val (congrFun er k)) i.1.1) (wi (by omega))⟩,
   fun ⟨d,hd,e⟩=>e ▸ fun v g=>by
     obtain ⟨k,rfl⟩:=Io.2 v;have :k.1≠0:=fun q=>g (LS Ip (LB q))
     rw[ps,Fin.lt_def,wi hd,a2 (wi hd)];dsimp[Ip,Ih,c];split_ifs<;>omega⟩
 have iv {d i} (hd:d≤n):i∈inversionSet b (w d)↔∃ k:Fin n,k.1<d∧It k=i:= by
   simp only[inversionSet,LK,mem_univ,true_and,ps,Fin.lt_def,wi hd i,a2 (wi hd) i,c,not_lt,It,
    Subtype.ext_iff,Prod.ext_iff,LC,Fin.val_zero,Fin.val_succ]
   exact⟨fun ⟨_,h⟩=>⟨⟨i.1.2-1,by split_ifs at h<;>omega⟩,
     by dsimp;split_ifs at h<;>omega⟩,
     fun ⟨j,_,_,_⟩=>by have :=j.2;split_ifs<;>omega⟩
 have ln {d} (hd:d≤n):weylLength b (w d)=d:=(card_nbij
   (fun j:Fin d=>It ⟨j,by omega⟩) (fun j _=>(iv hd).mpr ⟨_,j.2,rfl⟩)
   (fun _ _ _ _ e=>LB (Nat.succ.inj (LS (·.1.2.1) e)))
   fun _ m=>let ⟨k,l,e⟩:=(iv hd).mp m;⟨⟨k,l⟩,mem_univ _,e⟩).symm.trans (card_fin d)
 have ci {d β} (hd:d≤n) (h:β∈AF b (w d)):=(iv hd).mp (by
   classical
   rcases LK.1 h with ⟨_,bp,_⟩
   simp only[inversionSet,LK,mem_univ,true_and];refine⟨bp,fun g=> ?_⟩
   rcases F7 b (w d*W β) with ⟨z,K,hz,_,k⟩
   rcases KV b hz K bp (k ▸ (KX (w d) β).symm ▸
     mt (I8 b _).mpr (not_not.mpr g)) with ⟨M,_,f⟩
   have :=KT b z M
   rw[← f,k,MI,KP,MK,hz] at *;omega)
 have wc {m} (h:m<n) :
     w (m+1)*W (It ⟨m,h⟩)=w m∧It ⟨m,h⟩∈AF b (w (m+1)):= by
   classical
   have l:w (m+1)*W (It ⟨m,h⟩)=w m:=wx (fun i=>(wi h (Il _ i)).trans
     (by change c _ (swap 0 (Fin.succ ⟨m,h⟩) i.1.1)=_;rw[swap_apply_def];split_ifs<;>
           simp only[LC,Fin.val_zero,Fin.val_succ,c] at *<;>
             split_ifs at *<;>omega)) (wi (le_of_lt h))
   exact⟨l,LK.2 ⟨mem_univ _,(ps _).mpr (Fin.succ_pos _),
     by rw[l,ln (le_of_lt h),ln h]⟩⟩
 exact⟨sp,fun i h=>by
     rw[rp];have :=(ps i).mp h;split_ifs<;>[simp;simp;omega;simp],
   mr,ln,iv,ci,wc,fun {r k j} hr e l=>by
     let z:=Il (swap 0 k.succ) (Ih j);rw[ps,Fin.lt_def,not_lt,← not_lt]
     exact(wi hr z ▸ a2 (wi hr) z ▸ not_lt.mpr
       (show c r (swap 0 k.succ j.succ)≤c r (swap 0 k.succ j.castSucc) by
         rw[show j.castSucc=k.succ from LB e.symm,swap_apply_right,
           swap_apply_of_ne_of_ne j.succ_ne_zero (Fin.ne_of_val_ne (by dsimp;omega))]
         dsimp[c];split_ifs<;>omega))⟩
private theorem IY (b : (IV n).Base) (p : b.support) {d} (hd : d ≤ n) (iv : ∀ i, i ∈
 inversionSet b (Is n d) ↔ ∃ k : Fin n, k.1 < d ∧ It k = i) : K3 (matherClass b p
 (Is n d)) = I9 b (univ.erase p) (IQ b d hd (single (Is n d) 1)):=by
 have cp (m) (h:m≤n) (z) :
     K3 (chernListCap b ((IT m h).map It) z)=IQ b m h (K3 z):= by
   induction m with
   | zero => rfl
   | succ m i =>
     have rx:(IV n).root' (It ⟨m,h⟩)=Ie 0-Ie (Fin.succ ⟨m,h⟩):=
       LinearMap.ext fun x=>(Iu (Ic (n:=n) ..) x).trans (Iv x ..)
     rw[IT,List.map_cons,chernListCap,foldr_cons,← chernListCap,
       K3.map_add,K4,i (le_of_lt h),rx];rfl
 have ml {m} (h:m≤n) (k):k∈IT m h↔k.1<m:= by
   induction m with
   | zero => simp[IT]
   | succ m i => simp[IT,i (le_of_lt h),Fin.ext_iff];omega
 have nd {m} (h:m≤n):(IT m h).Nodup:= by
   induction m with
   | zero => exact .nil
   | succ m i => exact .cons (by simp[ml]) (i _)
 let H:=I9 b (univ.erase p)
 have pq (x):H (single x 1)=@ite _ (IsMinCosetRep b p x) (Classical.dec _) (single x 1) 0:= by
   unfold H I9;rw[M5,MF];split_ifs with u v v<;>
     [rfl;cases v fun j m=>u j (mem_erase.mpr ⟨m,mem_univ j⟩);
       cases u fun j m=>v j (mem_erase.mp m).1;rfl]
 have pr (x):K3 (parabolicPush b p x)=H (K3 x):=
   induction_linear x (by rw[map_zero,map_zero,map_zero])
     (fun _ _ u v=>by rw[MB,MB,u,v,MB,MB]) fun u c=>by
       unfold parabolicPush;rw[M5,K3.map_smul,
         K6,← Int.cast_smul_eq_zsmul ℚ,H.map_smul,pq]
       split_ifs<;>[rw[K6,Int.cast_one,MF];
         rw[MG,map_zero,MG]]
 rw[← matherClass_eq_of_perm b p _ _ (List.perm_of_nodup_nodup_toFinset_eq
   ((nd hd).map (f:=It) fun _ _ e=>LB (Nat.succ.inj (LS (·.1.2.1) e)))
   (nodup_toList _)
   (by ext i;simp[iv i,ml])),pr,cp d hd,K6,Int.cast_one,one_smul]
private theorem IW (b : (IV n).Base) (J : Finset b.support) {m k} (hk : k ≤ m) (h : k ≤ n) (j
 : Fin n) (hj : m + 1 = j.1) (s : b.support) (sj : s ∈ J) (hs : s.1 = Ih j) (u : (IV
 n).weylGroup) (gn : ¬b.IsPos (u.1.indexEquiv (Ih j))) : I9 b J (IQ b k h (single u
 1)) = 0:=by
 let R:=IJ b s;let W:=ofIdx (IV n)
 have cm (t):t≤m→∀ (h:t≤n) y,IQ b t h (R y)=R (IQ b t h y):= by
   induction t with
   | zero => exact fun _ _ _=>rfl
   | succ t i =>
     intro ht h y;let q:IX n →ₗ[ℚ] ℚ:=Ie 0-Ie (Fin.succ ⟨t,h⟩)
     have z:q ((IV n).coroot s.1)=0:= by
       rw[hs];change Ib j.castSucc j.succ 0-Ib j.castSucc j.succ _=0
       simp only[Ib,LC,Fin.val_zero,Fin.val_succ,Fin.val_castSucc];split_ifs<;>norm_num<;>omega
     have rf:IF (IV n) s.1 q=q:= by rw[IF,z,zero_smul,sub_zero]
     let y':=IQ b t (le_of_lt h) y;have e:=i (le_of_lt ht) (le_of_lt h) y
     have wg:=KK b s q y'
     rw[rf,show q _•_=(0:_→₀ℚ) from z.symm ▸ zero_smul ℚ _,MQ] at wg
     change _+KD b q _=R (y'+KD b q y');rw[e,wg,MB];rfl
 rw[show single u 1=R (single (u*W s.1) 1) by
   unfold R IJ;rw[M5,MF,LM ((KX u _).symm
     ▸ (I8 b _).mp (hs.symm ▸ gn))]
   simp[W,MI,KP],cm k hk,IA b sj]
private theorem z3 (b : (IV n).Base) (q m) (h : m ≤ n) (x) :
 KD b q (IQ b m h x) = IQ b m h (KD b q x):=by
 induction m with
 | zero => rfl
 | succ m i =>
   have e:=i (le_of_lt h)
   have c:=LinearMap.congr_fun (KF b q (Ie 0-Ie (Fin.succ ⟨m,h⟩))).eq (IQ b m (le_of_lt h) x)
   rw[M3,M3,e] at c;simp only[IQ,M3,LinearMap.add_apply,End.one_apply,map_add,e,c]
private theorem z4 {α : Type} (v : ℕ → α) (r a : ℕ) :
 IR v (r + 1) a + IR v r a = IR v (r + 1) (a + 1):=by
 simp only[IR];rw[M6,sum_range_succ _ (r+1),add_right_comm,← M7]
 refine LU _ (V rfl fun j h=> ?_) (by simp)
 rw[show r+1-j=r-j+1 by have :=LL.1 h;omega,← single_add,MP,← Nat.cast_add,← choose_succ_succ]
private theorem IS {d} (hn : 1 ≤ n) (hd : d ≤ n) : matherClass (IZ n) (Ip ⟨0, hn⟩) (Is
 n d) = ∑ j ∈ range (d + 1), single (Is n j) ↑((d + 1).choose (j + 1)):=by
 rcases IP hn with ⟨_,_,mr,ln,iv,ci,wc,ng⟩;apply K5
 let b:=IZ n;let w:=Is n;let p:b.support:=Ip ⟨0,hn⟩
 have h0:∀ u∈univ.erase p,(Ie 0) ((IV n).coroot u.1)=0:=fun u hu=>by
   obtain ⟨k,rfl⟩:=Io.2 u;change Ib k.castSucc k.succ 0=0
   simp[Ib,k.succ_ne_zero.symm,show 0≠k.castSucc from fun e=>
     (mem_erase.mp hu).1 (LS Ip (LB (show k.1=0 from LS (·.1) e.symm)))]
 have sk (j:Fin n) (hj:j.1≠0):∃ s∈univ.erase p,s.1=Ih j:=⟨Ip j,
   mem_erase.mpr ⟨fun e=>hj (LS (·.1) (Io.1 e)),mem_univ _⟩,rfl⟩
 revert mr ln iv ci wc ng;change (∀ u,IsMinCosetRep b p u↔_) →
   (∀ {d},_→weylLength b _=_)→(∀ {d i},_→(i∈inversionSet b _↔_)) →
   (∀ {d β},_→β∈AF b _→_)→(∀ {m} (h:m<n),_∧_∈AF b _) →
   (∀ {r} {k j:Fin n},_→_→_→ ¬b.IsPos _)→K3 (matherClass b p (w d))=_
 clear_value p b;intro mr ln iv ci wc gn
 let J:=univ.erase p;let H:=I9 b J;let g (m):=single (w m) (1:ℚ)
 let F:=IQ b;let C:=KD b;let W:=ofIdx (IV n)
 have rk {r m} (hr:r≤n) (hl:m+1<r) {k} (hk:k≤m) (h:k≤n) :
     H (F k h (single (w r*W (It ⟨m,by omega⟩)) 1))=0:=
   let ⟨s,sj,hs⟩:=sk ⟨m+1,by omega⟩ m.succ_ne_zero
   IW b J hk h _ rfl s sj hs _ (gn hr rfl hl)
 have pq (x):H (single x 1)=@ite _ (IsMinCosetRep b p x) (Classical.dec _) (single x 1) 0:= by
   unfold H I9;rw[M5,MF];split_ifs with u v v<;>
     [rfl;cases v fun j m=>u j (mem_erase.mpr ⟨m,mem_univ j⟩);
       cases u fun j m=>v j (mem_erase.mp m).1;rfl]
 have cv {r} (hr:r<n) (q) (T:End ℚ _) (z:∀ t:Fin n,t.1<r →q ((IV n).coroot (It t))=0∨T
  (single (w (r+1)*W (It t)) 1)=0) :
     T (C q (g (r+1)))=q ((IV n).coroot (It ⟨r,hr⟩))•T (g r):= by
   rw[show C q=KD b q from rfl,KD,linearCombination_single,one_smul,map_sum,
    Finset.sum_eq_single (It ⟨r,hr⟩)
     (fun β hβ ne=>by
       rcases ci hr hβ with ⟨t,ht,rfl⟩;rw[M9]
       rcases z t (lt_of_le_of_ne (Nat.le_of_lt_succ ht) fun e=>
         ne (LS It (LB e))) with e | e
       · rw[e,zero_smul]
       · rw[show ofIdx _ _=W _ from rfl,e,MG])
     (fun h=>(h (wc hr).2).elim),map_smul,(wc hr).1]
 have hg {r} (hr:r≤n):H (g r)=g r:= by rw[pq,LM ((mr _).mpr ⟨r,hr,rfl⟩)]
 have hc (r a) (_ :r<n):H (C (Ie 0) (IR w (r+1) a))=IR w r a:= by
   let T:=H.comp (C (Ie 0))
   have sg (x) (c:ℚ):T (single x c)=c•T (single x 1):= by
     rw[← T.map_smul,smul_single,MD,MK]
   change T _=_;rw[IR,map_sum T,sum_range_succ',sg,show T (g 0)=0 by
     simp[T,C,g,w,KD,AF,ln n.zero_le],smul_zero,add_zero]
   exact V rfl fun j hj=>by
     have :=LL.1 hj;rw[sg,Nat.succ_sub_succ];change _•H (C _ (g _))=_
     rw[cv (by omega) _ H fun t ht=>
       .inr (rk (by omega) (Nat.succ_lt_succ ht) t.1.zero_le n.zero_le),hg (by omega),
       show (Ie 0) _=(1:ℚ) by change Ib 0 _ 0=1;simp[Ib,It],one_smul,
       show g j=single (w j) 1 from rfl,smul_single,smul_eq_mul,mul_one]
 have fm (r):∀ (hr:r≤n) m (hm:m≤r),
     H (F m (hm.trans hr) (g r))=IR w r (if m=r then r+1 else m):= by
   induction r with
   | zero => intro hr m hm;cases Nat.eq_zero_of_le_zero hm;simpa[F,IQ,IR,g] using hg hr
   | succ r ir =>
     intro hr m;induction m with
     | zero => intro _;rw[LO r.succ_ne_zero.symm,IR,sum_range_succ,sum_eq_zero
         fun j h=>by rw[show r+1-j=r-j+1 by have :=LL.1 h;omega];simp]
               simpa[F,IQ,g] using hg hr
     | succ m im =>
       intro hm;have ml:=lt_of_lt_of_le hm hr;let a:=le_of_lt ml
       let q:=Ie (Fin.succ ⟨m,ml⟩);let z:=F m a (g (r+1))
       have fe:F (m+1) ml (g (r+1))=z+C (Ie 0) z-F m a (C q (g (r+1))):=
         Finsupp.ext fun v=>by
           have ws:C (Ie 0-q) z v=C (Ie 0) z v-C q z v:=
             LS (· z v) ((KE b).map_sub (Ie 0) q)
           exact(LS (z v+ ·) (ws.trans (LS _ (LS (· v) (z3 b q m a _))))).trans
             (add_sub_assoc (z v) _ _).symm
       have u:H z=IR w (r+1) m:=
         (im (le_of_lt hm)).trans (LS (IR w (r+1)) (LO (by omega)))
       have cq:H (F m a (C q (g (r+1)))) =Ib 0 (Fin.succ ⟨r,hr⟩) (Fin.succ ⟨m,ml⟩)•H (F m a (g
        r)):=
         cv hr q (H.comp (F m a)) fun t ht=>if e:m=t.1 then
           .inr (by cases (LB e:(⟨m,ml⟩:Fin n)=t);exact rk hr (by omega) le_rfl a)
           else .inl (by change Ib 0 _ _=0;simp[Ib,It,Fin.ext_iff,e])
       have t1:H (z+C (Ie 0) z)=IR w (r+1) (m+1):=
         (H.map_add ..).trans ((LU _ u ((IC b J (Ie 0) h0 z).trans ((LS (H ∘
          C (Ie 0)) u).trans (hc r m hr)))).trans (z4 w r m))
       refine(LS H fe).trans ((H.map_sub ..).trans ((LU _ t1 cq).trans ?_))
       rcases eq_or_lt_of_le hm with eq | _
       · obtain rfl:=Nat.succ.inj eq
         have d1:Ib 0 (Fin.succ ⟨m,hr⟩) (Fin.succ ⟨m,ml⟩)= -1:= by simp[Ib]
         have v:=(ir (le_of_lt hr) m le_rfl).trans (LS (IR w m) (LM rfl))
         rw[d1,v];exact(Finsupp.ext fun x=>by simp[MS]).trans
           ((z4 w _ _).trans (LS (IR w _) (LM rfl).symm))
       · have d0:Ib 0 (Fin.succ ⟨r,hr⟩) (Fin.succ ⟨m,ml⟩)=0:= by
           simp[Ib,Fin.ext_iff,show m≠r by omega]
         rw[d0];exact(Finsupp.ext fun x=>by simp).trans
           (LS (IR w (r+1)) (LO (by omega)).symm)
 rw[IY b p hd fun _=>iv hd,show H (F d hd (g d))=_ from fm d hd d le_rfl,LM rfl,IR,map_sum
  K3]
 exact V rfl fun j h=>by simp[w,K6,
   Nat.choose_symm_of_eq_add (by have :=mem_range.mp h;omega:d+1=d-j+(j+1))]
end
section
open Equiv Finset Finsupp Nat Polynomial RootPairing
/-- Complete Mather polynomial classification for projective space `P^n = A_n / P_1` (`n >= 1`):
every Schubert variety `X_w` (`w in W^P`, `0 <= l(w) <= n`) has binomial Mather polynomial
`sum_{j = 0}^{l(w)} C(l(w) + 1, j + 1) x^j`, strictly positive, log-concave, and unimodal. -/
theorem typeA_projective_mather_classification (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ι M N : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (_ : AddCommGroup M) (_ : Module ℚ M) (_ : AddCommGroup N) (_ : Module ℚ N)
      (P : RootPairing ι ℚ M N) (_ : P.IsRootSystem) (_ : P.IsCrystallographic)
      (_ : P.IsReduced) (_ : P.IsIrreducible) (b : P.Base) (p : b.support),
      Fintype.card b.support = n ∧ Fintype.card ι = n * (n + 1) ∧ IsCominuscule b p ∧
      Nat.card {w : P.weylGroup // IsMinCosetRep b p w} = n + 1 ∧
      (∀ d : ℕ, d ≤ n → ∃! w : P.weylGroup, IsMinCosetRep b p w ∧ weylLength b w = d) ∧
      (∀ w : P.weylGroup, IsMinCosetRep b p w →
        matherPolynomial b p w = ∑ j ∈ Finset.range (weylLength b w + 1),
          Polynomial.C (((weylLength b w + 1).choose (j + 1) : ℕ) : ℤ) * Polynomial.X ^ j ∧
        HasPositiveCoeffs (weylLength b w) (matherPolynomial b p w) ∧
        IsLogConcave (weylLength b w) (matherPolynomial b p w) ∧
        IsUnimodal (weylLength b w) (matherPolynomial b p w)) := by
  rcases IP hn with ⟨sp,cm,mr,ln,_,_,_,_⟩
  let P:=IV n;let b:=IZ n;let p:=Ip ⟨0,hn⟩;let _ :P.IsRootSystem:=⟨sp,sp⟩
  refine⟨_,_,_,inferInstance,⟨p.1⟩,inferInstance,inferInstance,inferInstance,inferInstance,
    P,‹_›,inferInstance,inferInstance,?_,b,p,
    (Fintype.card_of_bijective Io).symm.trans (Fintype.card_fin n),?_,cm,?_,
    fun d hd=>⟨_,⟨(mr _).mpr ⟨d,hd,rfl⟩,ln hd⟩,fun u ⟨h,l⟩=>by
      rcases (mr u).mp h with ⟨_,hk,rfl⟩;exact ln hk ▸ l ▸ rfl⟩,fun u hu=> ?_⟩
  · let _ :Nonempty _ :=⟨p.1⟩;let _ :=P.nontrivial
    refine .mk' P fun q hq h0=>P.eq_top_of_mem_invtSubmodule_of_forall_eq_univ q h0 hq
      fun Φ ⟨i,hi⟩ h1 h2=>Set.eq_univ_of_forall fun j=> ?_
    have g {x y} (u:x∈Φ) (e:Ib x.1.1 x.1.2 y.1.1≠Ib x.1.1 x.1.2 y.1.2):y∈Φ:=
      of_not_not fun v=>e (sub_eq_zero.mp (by
        exact(Iv (Ic x.1.1 x.1.2) y.1.1 y.1.2).symm.trans (h2 y v (h1 ⟨x,u,rfl⟩))))
    have t {x y} (u:x∈Φ) (o:x.1.1=y.1.1∨x.1.2=y.1.2):y∈Φ:=g u (by
      have :=x.2;rcases o with e | e<;>
        simp only[Ib,e,if_true,y.2,y.2.symm,if_false]<;>split_ifs<;>norm_num<;>
          simp_all)
    exact if h:i.1.1=j.1.2 then t (g (y:=⟨i.1.swap,i.2.symm⟩) hi
      (by simp[Ib,i.2,i.2.symm];norm_num)) (.inr h)
    else t (t (y:=⟨(i.1.1,j.1.2),h⟩) hi (.inl rfl)) (.inr rfl)
  · rw[(Fintype.card_congr (subtypeEquivRight fun _=>by simp[mem_offDiag])).trans
      (Fintype.card_coe (univ:Finset (Fin (n+1))).offDiag),offDiag_card,Finset.card_univ,
      Fintype.card_fin];exact Nat.sub_eq_of_eq_add (by ring)
  · rw[← Nat.card_congr (ofBijective (fun d:Fin (n+1)=>(⟨Is n d,(mr _).mpr
      ⟨d,by omega,rfl⟩⟩:{u // IsMinCosetRep b p u})) ⟨fun x y h=>LB (by
        simpa[b,ln (le_of_lt_succ x.2),ln (le_of_lt_succ y.2)] using
          LS (weylLength b ·.1) h),fun ⟨u,h⟩=>by
        rcases (mr u).mp h with ⟨d,_,rfl⟩;exact⟨⟨d,by omega⟩,rfl⟩⟩),Nat.card_fin]
  · rcases (mr u).mp hu with ⟨d,hd,rfl⟩;rw[ln hd];set f:=matherPolynomial b p (Is n d)
    have hf:f=∑ j∈range (d+1),C ((d+1).choose (j+1):ℤ)*X^j:= by
      classical
      change (matherClass b p (Is n d)).sum (fun u c=>C c*X^weylLength b u)=_
      rw[IS hn hd,← sum_finsetSum_index (by simp) (by simp[add_mul])]
      exact V rfl fun j h=>by
        rw[sum_single_index (by simp),ln (by have :=LL.1 h;omega)]
    have hc (k) (h:k≤d):f.coeff k=↑((d+1).choose (k+1)):= by
      simp[hf,finsetSum_coeff,lt_succ_of_le h]
    have cr:=choose_succ_right_eq (d+1)
    have mo {x k} (h:x≤k):2*k≤d+2→(d+1).choose x≤(d+1).choose k:=
      le_induction (fun _=>le_rfl) (fun t _ u _=>(u (by omega)).trans
        (Nat.le_of_mul_le_mul_right (cr t ▸ Nat.mul_le_mul_left _ (by omega)) t.succ_pos)) k h
    have cs (k) (_ :k≤d):=choose_symm_of_eq_add (by omega:d+1=k+1+(d-k))
    refine⟨hf,fun k h=>hc k h ▸ Int.ofNat_lt.mpr (choose_pos (by omega)),?_,d/2,
      d.div_le_self 2,
      fun i j _ _=>by simpa[hc i (by omega),hc j (by omega)] using mo (by omega) (by omega),
      fun i j _ _ _=>by
        simpa[hc j (by omega),hc i (by omega),cs j (by omega),cs i (by omega)] using
          mo (by omega) (by omega)⟩
    rintro (_ | i) _ _;· omega
    rw[Nat.add_sub_cancel,hc i (by omega),hc (i+2) (by omega),hc (i+1) (by omega),sq]
    exact Int.ofNat_le.mpr (Nat.le_of_mul_le_mul_right (by
      rw[mul_mul_mul_comm,← cr,cr (i+2),mul_mul_mul_comm,mul_comm (d+1-(i+1))]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
      (Nat.mul_pos (by omega) (i+2).succ_pos))
end
end
section
private def Jj : ℕ → ℕ → ℤ := quadricChernCoeff
section Gen
open Finset Polynomial Finsupp Equiv RootPairing weylGroup
private theorem Jo {d : ℕ} (m : ℕ) (h : m ≤ d) {f : Polynomial ℤ} (u : ∀ k < m, f.coeff k ≤
 f.coeff (k + 1)) (v : ∀ k, m ≤ k → k < d → f.coeff (k + 1) ≤ f.coeff k) : IsUnimodal d f := ⟨m, h,
 fun _ _ l => Nat.le_induction (fun _ => le_rfl) (fun k _ a _ =>
 (a (by lia)).trans (u k (by lia))) _ l, fun _ _ _ l => Nat.le_induction (fun _ => le_rfl)
 (fun k _ a _ => (v k (by lia) (by lia)).trans (a (by lia))) _ l⟩
private theorem JT {d : ℕ} {f : Polynomial ℤ} (o : f = ∑ j ∈ range (d + 1), C (((d + 1).choose
 (j + 1) : ℕ) : ℤ) * X ^ j) : HasPositiveCoeffs d f ∧ IsLogConcave d f ∧ IsUnimodal d f:=by
 have c j (h:j≤d):f.coeff j=(d+1).choose (j+1):= by
  simp[o,finsetSum_coeff,coeff_X_pow,Nat.lt_succ_of_le h]
 have e:=(d+1).choose_succ_right_eq
 refine⟨fun k h=>c k h ▸ by exact_mod_cast Nat.choose_pos (by lia),fun j _ _=> ?_,
  Jo (d/2) (by lia) (fun k _=>by
   rw[c k (by lia),c (k+1) (by lia)];exact_mod_cast Nat.le_of_mul_le_mul_right
    (show _*(k+2)≤_*(k+2) by rw[e];exact Nat.mul_le_mul_left _ (by lia)) (by lia))
   fun k _ _=>by
    rw[c k (by lia),c (k+1) (by lia)];exact_mod_cast Nat.le_of_mul_le_mul_right
     (show _*(d+1-(k+1))≤_*_ by rw[← e];exact Nat.mul_le_mul_left _ (by lia))
     (by lia)⟩
 rw[c (j-1) (by lia),c j (by lia),c (j+1) (by lia),show j-1+1=j by lia]
 exact_mod_cast Nat.le_of_mul_le_mul_right (show _*((d+1-j)*(j+2))≤_*_ by
  rw[mul_mul_mul_comm,← e j,e (j+1),sq,mul_mul_mul_comm,mul_comm (j+1)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by lia) (by lia))) (Nat.mul_pos (by lia) (by lia))
private theorem Ji (z : Bool) (n : ℕ) (hn : 3 ≤ n + z.toNat) {f : Polynomial ℤ} (c : ∀ j ≤ 2 * n
 - (2 - z.toNat), f.coeff j = (if j < n then 2 else 1) * Jj (2 * n + z.toNat) (2 * n - (2 -
 z.toNat) - j)) :
 let D := 2 * n - (2 - z.toNat); HasPositiveCoeffs D f ∧ IsUnimodal D f ∧
  (IsLogConcave D f ↔ n = 3 - z.toNat) ∧ (4 ≤ n + z.toNat → ∀ j, 1 ≤ j → j + 1 ≤ D →
   (f.coeff j ^ 2 < f.coeff (j - 1) * f.coeff (j + 1) ↔ j = n)):=by
 intro D;let N:=2*n+z.toNat;have :z.toNat≤1:= by cases z<;>simp
 rcases quadricChernCoeff_pos_and_logConcave,quadricChernCoeff_logConcave_failure with
  ⟨⟨_,P,L,I,M⟩,B,E⟩
 have K j (_ :1≤j) (_ :j+1≤D) :
  f.coeff j^2< f.coeff (j-1)*f.coeff (j+1)↔j=n∧n≠3-z.toNat := by
  rw[c (j-1) (by lia),c j (by lia),c (j+1) (by lia)];by_cases e:j=n
  · rw[e,LO (by lia),LM (by lia),LO (by lia),ML,ML,MI]
    simp only[true_and];rcases eq_or_ne n (3-z.toNat) with rfl | ne
    · cases z<;>simp[Jj,quadricChernCoeff,Nat.choose]
    · rw[iff_of_true ne trivial];cases z
      · dsimp only[D,N,Bool.toNat_false] at hn ne ⊢
        simpa[Jj,show 2*n-2-(n-1)=n-1 by lia,show 2*n-2-n=n-2 by lia,
         show 2*n-2-(n+1)=n-3 by lia] using E n (by lia)
      · dsimp only[D,N,Bool.toNat_true] at hn ne ⊢
        simpa[Jj,show 2*n-1-(n-1)=n by lia,show 2*n-1-n=n-1 by lia,
         show 2*n-1-(n+1)=n-2 by lia] using B n (by lia)
  · have h:=L N (D-j) (by lia) (by lia) (by lia)
    rw[show D-j-1=D-(j+1) by lia,show D-j+1=D-(j-1) by lia,MJ] at h
    simp only[e,false_and,iff_false,not_lt,mul_mul_mul_comm,mul_pow]
    exact mul_le_mul (by split_ifs<;>lia) h (mul_nonneg (P N _ (by lia) (by lia)).le
     (P N _ (by lia) (by lia)).le) (by split_ifs<;>lia)
 exact⟨fun k h=>c k h ▸ mul_pos (by split_ifs<;>lia) (P N _ (by lia) (by lia)),Jo (n-1)
  (by lia) (fun k _=>by
   have :=M N (D-k-1) (by lia) (by lia) (by lia);rw[c k (by lia),c (k+1) (by lia),LM (by lia),
    LM (by lia),show D-k=D-k-1+1 by lia,show D-(k+1)=D-k-1 by lia];dsimp only[Jj];linarith)
  fun k _ _=>by
   have :=P N (D-k-1) (by lia) (by lia);have :=I N (D-k-1) (by lia) (by lia)
   rw[c k (by lia),c (k+1) (by lia),LO (by lia),show D-k=D-k-1+1 by lia,
    show D-(k+1)=D-k-1 by lia];dsimp only[Jj];split_ifs<;>linarith,
  ⟨fun h=>by_contra fun e=>((K n (by lia) (by lia)).mpr ⟨rfl,e⟩).not_ge (h n (by lia)
   (by lia)),fun e j a r=>not_lt.mp (by simp[K j a r,e])⟩,
  fun _ j a r=>by simp[K j a r,show n≠3-z.toNat by lia]⟩
variable {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
 {P : RootPairing ι ℚ M N} [P.IsCrystallographic] [P.IsReduced]
private def JC (b : P.Base) (w : P.weylGroup) : Ideal (KM b) :=
 ⟨⟨⟨fun u => u.1 (single w 1) = 0, fun {u v} a c => by
  change u.1 _+v.1 _=0;rw[a,c,MQ]⟩,rfl⟩,
  fun c _ h=>(LS c.1 h).trans (map_zero _)⟩
private def JW (b : P.Base) (w : P.weylGroup) := Ideal.Quotient.mkₐ ℚ (JC b w)
private theorem Jr (b : P.Base) (w : P.weylGroup) (v : Dual ℚ N) : JW b w (KC b v) ^
 (weylLength b w + 1) = 0:=by
 rw[← map_pow];exact Ideal.Quotient.eq_zero_iff_mem.mpr (KH b v fun _ y
  =>by rw[mem_singleton.mp (support_single_subset y)];lia)
private theorem JY {R : Type} [CommRing R] (q : R) {m : ℕ} (o : q ^ m = 0) : (1 + q) * ∑ i ∈
 range m, (-q) ^ i = 1:=by have u:=geom_sum_mul (-q) m;rw[neg_pow,o,MM] at u;linear_combination -u
private theorem JM {R : Type} [CommRing R] [Algebra ℚ R] {t : ℕ} {y v : R} (hv : y * v = 1) (x :
 Fin t → R) (p : ∀ r, 0 < r → ∑ a, x a ^ r = 0) : ∏ a, (y - x a) = y ^ t:=by
 let L:=ofFn fun a=> -(v*x a)
 have g (M:List R):M.foldr (fun c a=>a+c*a) 1=(M.map (1+ ·)).prod:= by
  induction M with | nil=>rfl | cons _ _ I=>simp[I];ring
 have e k:o L (k+1)=0:= by
  have c:=LS (algebraMap ℚ R (k+1:ℚ)⁻¹* ·) (F3 L (k+1) k.succ_pos)
  rwa [← map_natCast (algebraMap ℚ R),← mul_assoc,← map_mul,Nat.cast_succ,inv_mul_cancel₀
   (by positivity),map_one,one_mul,sum_eq_zero fun j _=>by
    simp only[L,ID,List.map_ofFn,List.sum_ofFn,Function.comp_def]
    simp_rw[neg_pow (v*_),mul_pow,← MI,← Finset.mul_sum,p _ j.succ_pos,mul_zero,zero_mul],
     mul_zero] at c
 have u:∏ a,(1+ -(v*x a))=1:= by
  simpa[L,List.map_ofFn,List.prod_ofFn,Function.comp_def,e,o] using (g L).symm.trans
   ((F9 L _ (Nat.lt_succ_self _)).trans (sum_range_succ' ..))
 rw[← mul_one (y^t),← u,show y^t=∏ _ :Fin t,y by simp,← prod_mul_distrib]
 exact prod_congr rfl fun a _=>by linear_combination hv*x a
private theorem Jh (b : P.Base) (w : P.weylGroup) {t d : ℕ} {y v : KM b ⧸ JC b w}
 (hv : y * v = 1) (f : Fin t → Dual ℚ N) (p : ∀ r, 0 < r → ∑ a, (KD b (f a) ^ (d *
 r)) (single w 1) = 0) : ∏ a, (y - JW b w (KC b (f a)) ^ d) = y ^ t := JM hv _ fun r h => by
 simp_rw[← pow_mul,← map_pow];rw[← MA];exact Ideal.Quotient.eq_zero_iff_mem.mpr
  ((map_sum ((LinearMap.applyₗ _).comp (KM b).val.toLinearMap) ..).trans (p r h))
private theorem JN {B A : Type} [CommRing B] [Algebra ℚ B] [CommRing A] [Algebra ℚ A] (f : B
 →ₐ[ℚ] A) (z : Bool) {m D : ℕ} (l : D = 2 * m + z.toNat) (e : Fin (m + 1) → B) (n : f (e 0) ^ (D +
 1) = 0) (hp : ∀ {y v : A}, y * v = 1 → ∏ a, (y - f (e a) ^ 2) = y ^ (m + 1)) : f ((if z then 1 + e
 0 else 1) * ∏ i : Fin m, ((1 + e 0 - e i.succ) * (1 + e 0 + e i.succ))) = ∑ j ∈ range (2 * m +
 z.toNat + 1), (Jj (2 * m + z.toNat + 2) j : ℚ) • f (e 0) ^ j:=by
 simp_rw[Algebra.smul_def,map_intCast];subst l;set D:=2*m+z.toNat;set h:=f (e 0)
 have R r:(1+2*h)*∑ j∈range (r+1),(Jj (D+2) j:A)*h^j =2*Jj (D+2) r*h^(r+1) +
   ∑ j∈range (r+1),((D+2).choose j:A)*h^j:= by
  induction r with | zero=>simp[Jj,quadricChernCoeff];ring | succ r I=>
   rw[M6,MN,I,sum_range_succ _ (r+1),Jj,quadricChernCoeff]
   simp only[Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,pow_succ];ring
 have u:(∑ j∈range (D+1),(-(2*h))^j)*(1+2*h)=1:=
  (mul_comm ..).trans (JY (2*h) (by rw[mul_pow,n,MM]))
 suffices o:(1+2*h)*f _=(1+2*h)*∑ j∈range (D+1),_ by
  have c:=LS ((∑ j∈range (D+1),(-(2*h))^j)* ·) o
  rwa [← mul_assoc,u,one_mul,← mul_assoc,u,one_mul] at c
 rw[R D,n,mul_zero,zero_add,map_mul,map_prod,
  show (1+2*h)*(f _*∏ i:Fin m,_)=(if z then 1+h else 1)*∏ a,((1+h)^2 -
   f (e a)^2) by
    rw[Fin.prod_univ_succ,prod_congr rfl fun i _=>show f _=(1+h)^2-f (e i.succ)^2 by
     simp only[map_mul,map_sub,MB,map_one];dsimp only[h];ring]
    cases z<;>simp only[↓reduceIte,false_eq_true,MB,map_one]<;>dsimp only[h]<;>
     ring,
  hp (by rw[← mul_pow,JY _ n,one_pow]),← pow_mul,show (if z then 1+h else 1) *
   (1+h)^(2*(m+1))=(h+1)^(D+2) by
    rw[show 2*(m+1)=2*m+2 from rfl,add_comm h]
    cases z;exacts [one_mul _,(pow_succ' ..).symm],
  add_pow,sum_range_succ,sum_range_succ,pow_succ _ (D+1),n];simp[MJ]
private theorem JL (z : Bool) (b : P.Base) {m : ℕ} (E : Fin (m + 1) → Dual ℚ N) (hi : ∀ s
 : b.support, ∃ (g : Perm (Fin (m + 1))) (e : Fin (m + 1) → ℤ), (∀ a, e a = 1 ∨ e a = -1) ∧ ∀ a,
 IF P s.1 (E a) = (e a : ℚ) • E (g a)) {w : P.weylGroup} (l : weylLength b w = 2 * m + z.toNat) :
 JW b w ((if z then 1 + KC b (E 0) else 1) * ∏ i : Fin m, ((1 + KC b (E 0) - KC b (E i.succ))
 * (1 + KC b (E 0) + KC b (E i.succ)))) = ∑ j ∈ range (2 * m + z.toNat + 1), (Jj (2 * m +
 z.toNat + 2) j : ℚ) • JW b w (KC b (E 0)) ^ j :=
 JN (JW b w) z l (KC b <| E ·) (Jr b w (E 0)) fun o =>
  Jh b w (d := 2) o E fun _ h => A9 b E hi h _
private theorem JK (b : P.Base) (S : List b.support) (F : Fin (S.length + 1) → Dual ℚ N)
 (hr : weylLength b (KU b S) = S.length) (hm : ∀ s ∈ S, ∃ g : Perm (Fin (S.length + 1)), ∀ a,
 IF P s.1 (F a) = F (g a)) : JW b (KU b S) (∏ i : Fin S.length, (1 + KC b (F 0 - F
 i.succ))) = ∑ j ∈ range (S.length + 1), ((S.length + 1).choose j : ℚ) • JW b (KU b S)
 (KC b (F 0)) ^ j :=by
 have G {B A:Type} [CommRing B] [Algebra ℚ B] [CommRing A] [Algebra ℚ A] (f:B →ₐ[ℚ] A) {d D:ℕ}
  (l:D=d) (e:Fin (d+1)→B) (n:f (e 0)^(D+1)=0) (hp:∀ {y v:A},y*v=1→∏ a,(y-f (e a)^1)=y^(d+1)) : f (∏
  i:Fin d,(1+(e 0-e i.succ))) =
    ∑ j∈range (d+1),((d+1).choose j:ℚ)•f (e 0)^j:= by
  subst l;rw[map_prod,show ∏ i:Fin D,f (1+(e 0-e i.succ)) =
   ∏ a,(1+f (e 0)-f (e a)^1) by rw[Fin.prod_univ_succ];simp[add_sub_assoc],
   hp (JY _ n),add_comm 1,add_pow,sum_range_succ,n];simp[Algebra.smul_def,MJ]
 have Q r (_ :0<r):∑ a,(KD b (F a)^(1*r)) (single (KU b S) 1)=0:= by
  classical
  rw[ML];have l1:weylLength b 1=0:= by simp[weylLength,inversionSet]
  suffices ∀ A⊆S,weylLength b (KU b A)=A.length→∑ a,(KD b (F a)^r) (single (KU b
   A) 1)=0 from this S (fun _=>id) hr
  intro A;induction A using List.reverseRecOn with
  | nil =>
    exact fun _ _=>sum_eq_zero fun a _=>KH b (F a) fun _ u=>by
     rw[mem_singleton.mp (support_single_subset u)];change weylLength b 1<r;lia
  | append_singleton A s I =>
    intro hA l;obtain ⟨g,o⟩:=hm s (hA (by simp));set u:=KU b A
    have :=l1 ▸ one_mul u ▸ KT b 1 A
    rw[KW,List.length_append,List.length_singleton] at l
    have :weylLength b (u*ofIdx P s.1)=A.length+1:=l
    have p:b.IsPos (u.1.indexEquiv s.1):= by_contra fun q=>by
     have :=KR b u s q;lia
    have :=KS b u s p
    rw[KW,show single (u*ofIdx P s.1) (1:ℚ)=IJ b s (single u 1) by
     simp[IJ,p]];simp_rw[KI,o,M7,← map_sum]
    rw[Equiv.sum_comp g fun a=>(KD b (F a)^r) (single u 1),
     I (fun _ m=>hA (by simp[m])) (by lia),map_zero,zero_add]
    refine smul_right_injective _ (two_ne_zero' ℚ) ?_
    simp only[two_smul,MG];conv_lhs=>arg 1;rw[← Equiv.sum_comp g]
    rw[← M7];exact sum_eq_zero fun a _=>by
     have e1:=o (g a);rw[← o a,IH] at e1
     rw[← e1,show F (g a) (P.coroot s.1)= -F a _ by
      simp[← o a,IF,P.root_coroot_eq_pairing];ring,neg_smul,neg_add_eq_zero,
      ← sum_range_reflect];exact LS (F a (P.coroot s.1)• ·) (V rfl fun j h=>
       by rw[Nat.sub_sub_self (by have :=LL.1 h;lia)]
          exact LI (KG b ..) _)
 simp_rw[map_sub]
 exact G (JW b _) hr (KC b <| F ·) (Jr b _ _) fun o=>Jh b _ (d:=1) o F Q
private theorem J6 (b : P.Base) [DecidableEq b.support] (p : b.support) {w : P.weylGroup} {D :
 ℕ} (c a : ℕ → ℤ) (v : Dual ℚ N) (m : JW b w (∏ r ∈ inversionSet b w, (1 + KC b (P.root'
 r))) = ∑ k ∈ range (D + 1), (c k : ℚ) • JW b w (KC b v) ^ k) (x : ∀ k ≤ D, linearCombination ℚ
 ((X : Polynomial ℚ) ^ weylLength b ·) (I9 b (univ.erase p) ((KD b v ^ k) (single w
 1))) = (a (D - k) : ℚ) • X ^ (D - k)) : matherPolynomial b p w = ∑ j ∈ range (D + 1), C (a j * c
 (D - j)) * X ^ j:=by
 classical
 have K L y:K3 (chernListCap b L y) =
  ((L.map fun r=>1+KC b (P.root' r)).prod).1 (K3 y):= by
  induction L with | nil=>rfl | cons r L I=>
   change K3 (chernListCap b L y+chevalleyCap b r (chernListCap b L y))=_
   rw[MB,K4,I];rfl
 refine Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
 rw[show (matherPolynomial b p w).map (Int.castRingHom ℚ)=linearCombination ℚ
  (X^weylLength b ·) (I9 b (univ.erase p) (K3 (chernListCap b _ _))) from
  (show ∀ y,(schubertPolynomial b (parabolicPush b p y)).map (Int.castRingHom ℚ) =
   linearCombination ℚ (X^weylLength b ·) (I9 b (univ.erase p) (K3 y)) from
   fun y=>Finsupp.induction_linear y (by simp[schubertPolynomial]) (fun _ _ a h=>by
    rw[map_add,schubertPolynomial,sum_add_index' (fun _=>by simp) (fun _ _ _=>by
     simp[add_mul]),Polynomial.map_add,map_add,map_add,map_add];exact LU _ a h)
    fun _ _=>by
     simp only[parabolicPush,I9,schubertPolynomial,K6,M5,M9,
      smul_eq_C_mul]
     split_ifs with h1 h2 h2
     · simp[sum_single_index]
     · exact(h2 fun j h=>h1 j (mem_erase.mp h).1).elim
     · exact(h1 fun j h=>h2 j (mem_erase.mpr ⟨h,mem_univ _⟩)).elim
     · simp) _,
  K,K6,Int.cast_one,one_smul,prod_map_toList,
  show (∏ r∈inversionSet b w,(1+KC b (P.root' r))).1 (single w 1)=∑ k∈range (D+1),(c
   k:ℚ)•(KD b v^k) (single w 1) from (sub_eq_zero.mp (Ideal.Quotient.eq.mp (m.trans (map_sum
   (JW b w) ..).symm))).trans (map_sum ((LinearMap.applyₗ _).comp (KM
   b).val.toLinearMap) ..),
  map_sum,map_sum,Polynomial.map_sum,← sum_range_reflect]
 exact V rfl fun j h=>by
  have l:=Nat.lt_succ_iff.1 (LL.1 h)
  simp only[Nat.add_sub_cancel,M9,x _ (Nat.sub_le D j),Nat.sub_sub_self l,Polynomial.map_mul,
   eq_intCast,Int.cast_mul,Polynomial.map_pow,Polynomial.map_X,
   smul_eq_C_mul,C_eq_intCast,Polynomial.map_intCast];ring
omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem J4 (b : P.Base) [DecidableEq b.support] (p : b.support) (f o : Dual ℚ M)
 (hf : ∀ s : b.support, f (P.root s.1) = if s = p then 1 else 0) (hl : ∀ r, f (P.root r) ≤ 1) (ho :
 ∀ s : b.support, 0 < o (P.root s.1)) : IsCominuscule b p ∧ ∀ r, b.IsPos r ↔ 0 < o (P.root r):=by
 classical
 let c r:=b.toWeightBasisInt.repr (P.rootSpanMem ℤ r)
 have ev (u:Dual ℚ M) r:u (P.root r)=∑ s,(c r s:ℚ)*u (P.root s.1):= by
  simpa[c,zsmul_eq_mul] using LS (u <| ·.1)
   (b.toWeightBasisInt.sum_repr (P.rootSpanMem ℤ r)).symm
 have ps {r} (h:b.IsPos r):0<o (P.root r):= by
  have g:=(Hw b r).mp h
  obtain ⟨s,_,l⟩:=(sum_pos_iff_of_nonneg fun s _=>g s).mp (Ht b r ▸ b.isPos_iff.1
   h)
  exact(ev o r).symm ▸ sum_pos' (fun i _=>mul_nonneg (by exact_mod_cast g i) (ho i).le)
   ⟨s,mem_univ _,mul_pos (by exact_mod_cast l) (ho s)⟩
 exact⟨fun r h=>by
  have :=(Hw b r).mp h p
  have :c r p≤1:= by exact_mod_cast (by have l:=hl r;rwa [ev f,
   show ∑ s,_=(c r p:ℚ) by simp[hf]] at l:(c r p:ℚ)≤1)
  lia,
  fun r=>⟨ps,fun h=>by_contra fun n=>by
   simpa[IL] using add_pos (ps ((I8 b r).mp n)) h⟩⟩
private theorem JO {α : Type} [Fintype α] (b : P.Base) [DecidableEq b.support] (p : b.support)
 (W : α ≃ {w // IsMinCosetRep b p w}) (v : Dual ℚ N) (v0 : ∀ j ≠ p, v (P.coroot j.1) = 0) (c
 : α → α → ℚ) (fc : ∀ {x y}, weylLength b (W y).1 + 1 = weylLength b (W x).1 → ∃ r, b.IsPos r ∧ (W
   x).1 * ofIdx P
 r = (W y).1 ∧ v (P.coroot r) = c x y) (x : α) (k : ℕ) : linearCombination ℚ ((X : Polynomial ℚ) ^
 weylLength b ·) (I9 b (univ.erase p) ((KD b v ^ (k + 1)) (single (W x).1 1))) = ∑ y with
 weylLength b (W y).1 + 1 = weylLength b (W x).1, c x y • linearCombination ℚ (X ^ weylLength b ·)
   (I9 b
 (univ.erase p) ((KD b v ^ k) (single (W y).1 1))):=by
 classical
 set J:=univ.erase p;have jo j (h:j∈J):v (P.coroot j.1)=0:=v0 j (mem_erase.mp h).1
 have ri {r q} (a:b.IsPos r) (h:b.IsPos q) (e:ofIdx P r=ofIdx P q):r=q:= by
  have o:P.reflection r (P.root r)=P.reflection q (P.root r):=
   LS (Equiv.weightHom P ·.1 (P.root r)) e
  rw[reflection_apply_self,reflection_apply] at o
  exact(IsReduced.eq_or_eq_neg r q fun l=>two_ne_zero ((LinearIndependent.pair_iff.1 l) 2
   (-P.coroot' q (P.root r)) (by rw[← sub_eq_zero] at o;convert neg_eq_zero.mpr o using 1
                                 module)).1).elim
   (P.root.injective ·) fun l=>((I8 b q).mpr
    (by rwa [show I6 P q=r from P.root.injective (by rw[IL,← l])]) h).elim
 have pw m:∀ u,I9 b J ((KD b v^(m+1)) u) =
   I9 b J ((KD b v^m) (I9 b J (KD b v u))):= by
  induction m with
  | zero =>
    intro u;symm;simp only[MV,End.one_apply]
    refine Finsupp.induction_linear (KD b v u) (by simp)
     (fun _ _ a h=>by rw[MB,MB,a,h]) fun _ _=>by
      simp only[I9,M5,M9];split_ifs<;>simp_all
  | succ m I =>
    intro u;rw[MT,M3,IC b J v jo,I,
     ← IC b J v jo,← End.mul_apply (KD b v),← MT]
 have pm {u}:A1 b J u↔IsMinCosetRep b p u:= by simp[J,A1,IsMinCosetRep]
 let S:=(AF b (W x).1).filter fun r=>IsMinCosetRep b p ((W x).1*ofIdx P r)
 rw[pw,show I9 b J (KD b v (single (W x).1 1))=∑ r∈S,
   v (P.coroot r)•single ((W x).1*ofIdx P r) 1 by
    rw[KD,M5,MF,MA,sum_filter]
    refine V rfl fun _ _=> ?_
    rw[M9,I9,M5,MF,smul_ite,MG]
    split_ifs with g1 g2 g2;exacts [rfl,(g2 (pm.mp g1)).elim,(g1 (pm.mpr g2)).elim,rfl]]
 simp only[MA,M9]
 refine sum_nbij (fun r=>if h:IsMinCosetRep b p ((W x).1*ofIdx P r) then W.symm ⟨_,h⟩ else x)
  ?_ ?_ ?_ ?_
 · intro r h;obtain ⟨c,m⟩:=LK.1 h
   rw[LK,dif_pos m,W.apply_symm_apply];exact⟨mem_univ _,(LK.1 c).2.2⟩
 · intro r hr q hq e;dsimp only at e;rw[dif_pos (LK.1 hr).2,
    dif_pos (LK.1 hq).2] at e;exact ri (LK.1 (LK.1 hr).1).2.1
    (LK.1 (LK.1 hq).1).2.1 (mul_left_cancel (LS (·.1) (W.symm.injective e)))
 · intro y hy;obtain ⟨r,a,e,_⟩:=fc (LK.1 hy).2
   have m:IsMinCosetRep b p ((W x).1*ofIdx P r):=e.symm ▸ (W y).2
   exact⟨r,LK.2 ⟨LK.2 ⟨mem_univ _,a,e.symm ▸ (LK.1 hy).2⟩,m⟩,
    by dsimp only;rw[dif_pos m];exact W.symm_apply_eq.mpr (LD e)⟩
 · intro r hr;obtain ⟨c,m⟩:=LK.1 hr;obtain ⟨_,a,l⟩:=LK.1 c
   rw[dif_pos m];set y:=W.symm ⟨_,m⟩;have ey:(W x).1*ofIdx P r=(W y).1:= by simp[y]
   obtain ⟨q,h,e,vc⟩:=fc (ey ▸ l);rw[ri a h (mul_left_cancel (ey.trans e.symm)),e,vc]
end Gen
section RS
open Finset Polynomial Finsupp Equiv RootPairing weylGroup
variable {z : Bool} {n t : ℕ}
private def Q (i : Fin n) : Fin n → ℚ := Pi.single i 1
private def O (a : Bool) : ℚ := if a then -1 else 1
private theorem Jc (a c : Bool) : O a * O c = O (xor a c):=by
 cases a<;>cases c<;>simp[O]
private theorem Jd : (∀ a, O a ≠ 0) ∧ Injective O :=
 ⟨by rintro (_ | _) <;> simp [O], fun a c h => by
  cases a<;>cases c<;>simp[O] at h ⊢<;>norm_num at h⟩
private def JV : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) →ₗ[ℚ] ℚ :=
 .mk₂ ℚ (fun x y => ∑ i, x i * y i) (fun _ _ _ => by simp [add_mul, M7])
  (fun _ _ _ => by simp [MI, Finset.mul_sum])
  (fun _ _ _ => by simp [MN, M7])
  fun _ _ _ => by simp [mul_left_comm, Finset.mul_sum]
private theorem Iw (i : Fin n) (x : Fin n → ℚ) : JV (Q i) x = x i:=by
 simp[JV,Q,Pi.single_apply]
private theorem JU (x y : Fin n → ℚ) : JV x y = JV y x:=by
 dsimp only[JV,LinearMap.mk₂_apply];exact V rfl fun _ _=>mul_comm ..
private theorem Iz (x : Fin n → ℚ) : ∑ i, x i • Q i = x :=
 funext fun _ => by simp [Q, Pi.single_apply]
private theorem Jt (x : Fin n → ℚ) (i j : Fin n) (a c : Bool) : JV x (O a • Q i +
 O c • Q j) = O a * x i + O c * x j:=by rw[JU,MB,M9,M9];simp[Iw]
private def JA (z : Bool) (n : ℕ) :=
 {q : (Fin n × Fin n) × Bool × Bool // q.1.1 < q.1.2 ∨ z = true ∧ q.1.1 = q.1.2 ∧ q.2.1 = q.2.2}
private instance s5c_1 : Fintype (JA z n) := inferInstanceAs (Fintype {_q // _})
private instance s5c_2 : DecidableEq (JA z n) := inferInstanceAs (DecidableEq {_q // _})
private def Jb {i j : Fin n} (l : i < j) (a c : Bool) : JA z n := ⟨((i, j), a, c), .inl l⟩
private def JX (o : z = true) (i : Fin n) (a : Bool) : JA z n:=⟨((i,i),a,a),.inr ⟨o,rfl,rfl⟩⟩
private def Jp (r : JA z n) : Fin n → ℚ:=O r.1.2.1•Q r.1.1.1+O r.1.2.2•Q
 r.1.1.2
private def Jk (r : JA z n) : Fin n → ℚ:=
 (if r.1.1.1=r.1.1.2 then (2⁻¹ :ℚ) else 1)•Jp r
private theorem Ix (r : JA z n) : JV (Jp r) (Jp r) = if r.1.1.1 = r.1.1.2 then 4
 else 2:=by
 rcases r with ⟨⟨⟨i,j⟩,a,c⟩,h⟩;dsimp only[Jp] at h ⊢;rw[Jt];rcases h with l | ⟨_,rfl,rfl⟩
 · cases a<;>cases c<;>norm_num[l.ne,l.ne',Q,Pi.single_apply,O]
 · cases a<;>norm_num[Q,O]
private theorem JZ : Injective (@Jp z n) := fun r q e => by
 have s (u:JA z n):univ.filter (Jp u · ≠0)={u.1.1.1,u.1.1.2}:= by
  ext k;rcases u with ⟨⟨⟨i,j⟩,a,c⟩,h⟩;dsimp only at h ⊢;rcases h with l | ⟨_,rfl,rfl⟩
  · by_cases p:k=i;· subst p;simp[Jp,Q,Pi.single_apply,l.ne,Jd.1]
    by_cases q:k=j;· subst q;simp[p,Jp,Q,Pi.single_apply,Jd.1]
    simp[p,q,Jp,Q,Pi.single_apply]
  · by_cases k=i<;>simp_all [Jp,Q,Jd.1,← two_mul]
 have o:({r.1.1.1,r.1.1.2}:Finset _)={q.1.1.1,q.1.1.2}:= by rw[← s,← s,e]
 rcases r,q with ⟨⟨⟨⟨i,j⟩,a,c⟩,hr⟩,⟨⟨u,w⟩,x,y⟩,hq⟩;dsimp only at hr hq o
 have :i.1≤j.1∧u.1≤w.1:=
  ⟨hr.elim (le_of_lt ·) fun h=>by simp[h.2.1],hq.elim (le_of_lt ·) fun h=>by simp[h.2.1]⟩
 obtain ⟨rfl,rfl⟩:i=u∧j=w:= by
  simp only[Finset.ext_iff,mem_insert,mem_singleton,LC] at o ⊢
  have :=o i;have :=o j;have :=o u;have :=o w;lia
 have c1:=congrFun e i;have c2:=congrFun e j
 rcases hr with l | ⟨_,p,q⟩<;>rcases hq with l' | ⟨_,f,g⟩
 · simp only[Jp,Q,Pi.add_apply,Pi.smul_apply,Pi.single_apply,MD,l.ne,l.ne',
    ↓reduceIte,MK,MM,MQ,MR,Jd.2.eq_iff] at c1 c2
   exact LD (Prod.ext rfl (Prod.ext c1 c2))
 · exact(l.ne f).elim
 · exact(l'.ne p).elim
 · subst p q g;simp only[Jp,Q,Pi.add_apply,Pi.smul_apply,Pi.single_apply,↓reduceIte,
    MD,MK,← two_mul,mul_eq_mul_left_iff,OfNat.ofNat_ne_zero,or_false,
    Jd.2.eq_iff] at c1;subst c1;rfl
private def J0 (r : JA z n) : Perm (Fin n) × (Fin n → Bool) :=(swap r.1.1.1 r.1.1.2, fun k =>
 (k = r.1.1.1 ∨ k = r.1.1.2) && !xor r.1.2.1 r.1.2.2)
private theorem J7 (r : JA z n) : (z = false → ∏ k, O ((J0 r).2 k) = 1) ∧ ∀ k, Q k
 - JV (Q k) (Jp r) • Jk r = O ((J0 r).2 k) • Q ((J0 r).1 k) :=by
 rcases r with ⟨⟨⟨i,j⟩,a,c⟩,hr⟩;refine⟨fun oz=> ?_,fun k=> ?_⟩
 · dsimp only[J0] at hr ⊢;have l:=hr.resolve_right (by simp[oz]);rw[← prod_filter_ne_one]
   cases h:xor a c;swap;· simp[O]
   rw[show (univ.filter fun k=>O _≠1)={i,j} by
    ext k;by_cases p:k=i<;>by_cases q:k=j<;>norm_num[p,q,O],prod_pair l.ne]
   norm_num[O]
 · dsimp only[J0,Jk,Jp] at hr ⊢;rw[Iw];rcases hr with l | ⟨_,rfl,rfl⟩
   · by_cases p:k=i<;>by_cases q:k=j<;>cases a<;>cases c<;>
      simp_all [l.ne,l.ne',swap_apply_of_ne_of_ne,Q,O]
   · ext m;by_cases p:k=i<;>by_cases q:m=i<;>cases a<;>
      norm_num[p,q,Q,Pi.single_apply,O]
private def JJ (r q : JA z n) : JA z n :=
 let g := (J0 r).1; let e := (J0 r).2; let i := q.1.1.1; let j := q.1.1.2
 if h : g i ≤ g j then ⟨((g i, g j), xor (e i) q.1.2.1, xor (e j) q.1.2.2), q.2.imp
  (fun l => h.lt_of_ne (g.injective.ne l.ne)) fun ⟨o, p, s⟩ =>
   ⟨o, LS g p, by dsimp only [i, j]; rw [p, s]⟩⟩
 else ⟨((g j, g i), xor (e j) q.1.2.2, xor (e i) q.1.2.1), .inl (lt_of_not_ge h)⟩
private def JI (z : Bool) (n : ℕ) : RootPairing (JA z n) ℚ (Fin n → ℚ) (Fin n →
 ℚ) :=
 have u (r : JA z n) : JV (Jk r) (Jp r) = 2:=by
  simp only[Jk,M9,LN,Ix,MD];split_ifs<;>norm_num
 have yv (r q:JA z n):Jp q-JV (Jp q) (Jp r)•Jk r=Jp (JJ r q):= by
  have h:∀ x y,Jp q-JV (Jp q) x•y =
    O q.1.2.1•(Q q.1.1.1-JV (Q q.1.1.1) x•y) +
     O q.1.2.2•(Q q.1.1.2-JV (Q q.1.1.2) x•y):=fun x y=>by
   simp only[Jp,MB,M9,LinearMap.add_apply,LN,smul_sub,
    add_smul,smul_assoc];abel
  have r1:Jp (JJ r q)=if (J0 r).1 q.1.1.1≤(J0 r).1 q.1.1.2 then
    O (xor ((J0 r).2 q.1.1.1) q.1.2.1)•Q ((J0 r).1 q.1.1.1) +
     O (xor ((J0 r).2 q.1.1.2) q.1.2.2)•Q ((J0 r).1 q.1.1.2) else
    O (xor ((J0 r).2 q.1.1.2) q.1.2.2)•Q ((J0 r).1 q.1.1.2) +
     O (xor ((J0 r).2 q.1.1.1) q.1.2.1)•Q ((J0 r).1 q.1.1.1):= by
   by_cases o:(J0 r).1 q.1.1.1≤(J0 r).1 q.1.1.2<;>simp only[JJ,o,↓reduceDIte,
    ↓reduceIte];exacts [rfl,rfl]
  rw[h,(J7 r).2,(J7 r).2,r1]
  simp only[MC,Jc,Bool.xor_comm q.1.2.1,Bool.xor_comm q.1.2.2]
  split_ifs;exacts [rfl,add_comm ..]
 have yr (r q:JA z n):Jk q-JV (Jk q) (Jp r)•Jk r=Jk (JJ r q):= by
  have e:(JJ r q).1.1.1=(JJ r q).1.1.2↔q.1.1.1=q.1.1.2:= by
   by_cases o:(J0 r).1 q.1.1.1≤(J0 r).1 q.1.1.2<;>simp only[JJ,o,↓reduceDIte]
   exacts [(J0 r).1.injective.eq_iff,eq_comm.trans (J0 r).1.injective.eq_iff]
  simp only[Jk,e,← yv,smul_sub,M9,LN,smul_assoc]
 { toLinearMap:=JV,coroot:=⟨Jp,JZ⟩,root_coroot_two:=u,reflectionPerm_root:=yr
   isPerfPair_toLinearMap:=.of_bijective _ ⟨fun _ _ h=>funext fun i=>by
     simpa[JU _ (Q i),Iw] using LinearMap.congr_fun h (Q i),
    fun f=>⟨(f <| Q ·),LinearMap.ext fun w=>by
     conv_rhs=>rw[← Iz w]
     simp[JV,map_sum,map_smul,MJ]⟩⟩
   root:=⟨Jk,fun r q h=>JZ (by
    have d:=LS (fun v=>JV v v) h
    have e:(r.1.1.1=r.1.1.2)↔(q.1.1.1=q.1.1.2):= by
     simp only[Jk,M9,LN,Ix,MD] at d
     by_cases p:r.1.1.1=r.1.1.2<;>by_cases o:q.1.1.1=q.1.1.2<;>
      simp only[p,o,↓reduceIte] at d ⊢<;>norm_num at d
    simp only[Jk,e] at h;exact smul_right_injective _ (by split_ifs<;>norm_num) h)⟩
   reflectionPerm r:=Function.Involutive.toPerm (JJ r) fun _=>JZ (by
    rw[← yv,← yv,map_sub,M9,M4,LN,u,MD,
     sub_smul,mul_smul,two_smul,MH];abel)
   reflectionPerm_coroot r q:=(show Jp q-JV (Jk r) (Jp q)•Jp r=_ by
    rw[JU (Jk r),Jk,M9,MD,MJ,mul_smul]).trans (yv r q) }
private theorem JG (r : JA z n) (k : Fin n) : Jk r k = 0 ∨ Jk r k = 1 ∨ Jk r k =
 -1:=by
 rcases r with ⟨⟨⟨i,j⟩,a,c⟩,hr⟩;dsimp only at hr;rcases hr with l | ⟨_,rfl,rfl⟩
 · by_cases p:k=i<;>by_cases q:k=j<;>cases a<;>cases c<;>
    norm_num[p,q,l.ne,Jk,Jp,Q,Pi.single_apply,O]
 · by_cases p:k=i<;>cases a<;>norm_num[p,Jk,Jp,Q,Pi.single_apply,O]
private theorem JH (r q : JA z n) : ∃ m : ℤ, JV (Jk r) (Jp q) = m ∧ |m| ≤ 2:=by
 have f (x:ℚ) (h:x=0∨x=1∨x= -1) s:∃ k:ℤ,O s*x=k∧|k|≤1:= by
  rcases h,s with ⟨rfl | rfl | rfl,_ | _⟩<;>simp only[O,↓reduceIte,false_eq_true,
   MM,MK,mul_neg,neg_neg]
  exacts [⟨0,by simp⟩,⟨0,by simp⟩,⟨1,by simp⟩,⟨-1,by simp⟩,⟨-1,by simp⟩,⟨1,by simp⟩]
 obtain ⟨a,ha,la⟩:=f _ (JG r q.1.1.1) q.1.2.1;obtain ⟨c,hc,lc⟩:=f _ (JG r q.1.1.2) q.1.2.2
 exact⟨a+c,by rw[Jp,Jt,ha,hc,Int.cast_add],(abs_add_le ..).trans (by lia)⟩
private instance s5c_7 : (JI z n).IsCrystallographic :=
 ⟨fun r q => let ⟨m, e, _⟩ := JH r q; ⟨m, e.symm⟩⟩
private instance s5c_8 : (JI z n).IsReduced := ⟨fun r q h => by
 have c x y : |(JI z n).pairingIn ℤ x y|≤2:= by
  obtain ⟨m,e,l⟩:=JH x y
  rwa [show (JI z n).pairingIn ℤ x y=m from Int.cast_injective (((JI z
   n).algebraMap_pairingIn ℤ x y).trans e)]
 have w:=((JI z n).coxeterWeightIn_eq_four_iff_not_linearIndependent ℤ).mpr h
 set a:=(JI z n).pairingIn ℤ r q;set d:=(JI z n).pairingIn ℤ q r
 have :=abs_le.mp (c r q);have :=abs_le.mp (c q r);change a*d=4 at w
 exact(show (a=2∧d=2)∨a= -2∧d= -2 by
  rcases (show a=2∨a= -2∨a=1∨a= -1∨a=0 by lia) with e | e | e | e | e<;>
   rw[e] at w ⊢<;>lia).imp
  (fun o=>LS Jk (((JI z n).pairingIn_two_two_iff ℤ r q).mp o))
  ((JI z n).pairingIn_neg_two_neg_two_iff ℤ r q).mp⟩
private def Je : (Fin n → ℚ) →ₗ[ℚ] ℚ := JV fun k => (n - k.1 : ℚ)
private theorem Iy {i j : Fin n} (h : i ≠ j) (a c : Bool) : 0 < Je (O a • Q i + O
 c • Q j) ↔ (if i < j then a else c) = false:=by
 have p {u w:Fin n} (l:u<w) x y :
  0<Je (O x•Q u+O y•Q w)↔x=false:= by
  have :(u.1:ℚ)<w.1∧(w.1:ℚ)<n:=⟨Nat.cast_lt.mpr l,Nat.cast_lt.mpr w.2⟩
  rw[Je,Jt];cases x<;>cases y<;>simp[O,l,l.not_gt]<;>linarith
 exact h.lt_or_gt.elim (fun l=>by simpa[l] using p l a c) fun l=>by
  simpa[l.not_gt,MP] using p l c a
private theorem Js (r : JA z n) : 0 < Je (Jk r) ↔ r.1.2.1 = false:=by
 rcases r with ⟨⟨⟨i,j⟩,a,c⟩,hr⟩;dsimp only at hr ⊢;rcases hr with l | ⟨_,rfl,rfl⟩
 · simpa[Jk,Jp,l.ne,l] using Iy l.ne a c
 · cases a<;>simp[Jk,Jp,Je,JU _ (Q _),Iw,O,i.2]
private def JS (k : Fin (t + 2)) : JA z (t + 2) :=
 if l : k.1 < t + 1 then Jb (show k < ⟨k.1 + 1, by lia⟩ from k.1.lt_succ_self) false true
 else if o : z = true then JX o k false
 else Jb (show ⟨t, by lia⟩ < k by simp [Fin.lt_def]; lia) false false
private theorem J8 (hm : 1 ≤ t + z.toNat) : (JI z (t + 2)).IsIrreducible :=
 IsIrreducible.mk' _ fun q hq ne => eq_top_iff.2 fun x _ => by
  have rf (r:JA z _) {v} (o:v∈q):JV v (Jp r)•Jk r∈q:= by
   have m:=q.sub_mem o (hq r o);rw[LinearEquiv.coe_coe,reflection_apply,sub_sub_cancel] at m;exact m
  have p {i j} (h:i≠j) s {v} (o:v∈q) : (v i+O s*v j)•(Q i+O s•Q
   j)∈q:=h.lt_or_gt.elim
   (fun l=>by have m:=rf (Jb l false s) o;rw[Jk,Jp,Jt] at m
              cases s<;>simpa[Jb,l.ne,O] using m)
   fun l=>by have m:=rf (Jb l s false) o;rw[Jk,Jp,Jt] at m
             cases s<;>simpa[Jb,l.ne,O,MP] using m
  obtain ⟨v,hv,v0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨i,hi⟩:∃ i,v i≠0:=Function.ne_iff.1 v0
  obtain ⟨u,hu⟩:∃ u,Q u∈q:=if o:z=true then ⟨i,by
   convert q.smul_mem (2*v i)⁻¹ (rf (JX o i false) hv) using 1
   rw[Jk,Jp,Jt];ext k
   simp[JX,O,← two_mul,← MI,inv_mul_cancel₀ hi]⟩
   else by
    have :1≤t:= by simpa[o] using hm
    let j:Fin (t+2):=⟨if i.1=0 then 1 else 0,by lia⟩
    let k:Fin (t+2):=⟨if i.1<2 then 2 else 1,by lia⟩
    have a:i≠j∧j≠k∧i≠k:= by dsimp only[j,k];simp only[ne_eq,LC];lia
    let s:=if v i+v j=0 then true else false;let c:=v i+O s*v j
    have c0:c≠0:= by
     dsimp only[c,s];split_ifs with h
     · simp only[O,↓reduceIte];exact fun o=>hi (by linarith)
     · simpa[O] using h
    have y:c•(Q i+O s•Q j)∈q:=p a.1 s hv
    have w r:(c*O s)•(Q j+O r•Q k)∈q:= by
     simpa[Q,Pi.single_apply,a.1.symm,a.2.1.symm,a.2.2.symm] using p a.2.1 r y
    exact⟨j,by
     convert q.smul_mem (2*(c*O s))⁻¹ (q.add_mem (w true) (w false)) using 1
     rw[← smul_add,show Q j+_+_=(2:ℚ)•Q j by simp[O];module,
      smul_smul,smul_smul,mul_assoc,mul_comm (c*O s),
      inv_mul_cancel₀ (mul_ne_zero (two_ne_zero' ℚ) (mul_ne_zero c0 (Jd.1 s))),
      one_smul]⟩
  rw[← Iz x];exact q.sum_mem fun j _=>q.smul_mem _ ((eq_or_ne u j).elim (· ▸ hu) fun e=>by
   simpa[Q,e.symm,O] using q.sub_mem hu (p e true hu))
private def Jq (u : (JI z n).weylGroup) := Equiv.weightHom (JI z n) u.1
private theorem J1 {u v : (JI z n).weylGroup} (h : ∀ i, Jq u (Q i) = Jq v (Q
 i)) : u = v :=
 LD (Equiv.weightHom_injective _ (LinearEquiv.ext fun x => by
  conv_lhs=>rw[← Iz x]
  conv_rhs=>rw[← Iz x]
  simp only[MA,M9];exact V rfl fun i _=>LS _ (h i)))
private def Jn (z s : Bool) {m : ℕ} (i : Fin m) : Bool := !z && s && (i.1 + 1 = m)
private def Ja {m : ℕ} (u : (JI z (m + 1)).weylGroup) (s : Bool) (d : Fin (m + 1)) :=
 Jq u (Q 0) = O s • Q d ∧
  ∀ i : Fin m, Jq u (Q i.succ) = O (Jn z s i) • Q (d.succAbove i)
private def J5 (z : Bool) {m : ℕ} (q : Bool × Fin (m + 1)) :=
 if q.1 then 2 * m + z.toNat - q.2.1 else q.2.1
private def JF (z s : Bool) {m : ℕ} (d : Fin (m + 1)) : Finset (JA z (m + 1)) :=
 (if h : z = true ∧ s = true then {JX h.1 0 false} else ∅) ∪ univ.biUnion fun i : Fin m =>
  image (Jb i.succ_pos false)
   (if i.1 < d.1 then {!Jn z s i} else if s then {true, false} else ∅)
private theorem JD {m : ℕ} {R : Type} [CommMonoid R] (f : JA z (m + 1) → R) (s : Bool) (d :
 Fin (m + 1)) : ∏ r ∈ JF z s d, f r = (if h : z = true ∧ s = true then f (JX h.1 0 false)
 else 1) * ∏ i : Fin m, if i.1 < d.1 then f (Jb i.succ_pos false (!Jn z s i)) else if s then
 f (Jb i.succ_pos false true) * f (Jb i.succ_pos false false) else 1:=by
 rw[JF,prod_union (disjoint_left.mpr fun _ x y=>by
  rcases mem_biUnion.mp y with ⟨_,_,y⟩;rcases mem_image.mp y with ⟨_,_,rfl⟩
  split_ifs at x<;>simp only[mem_singleton,notMem_empty] at x
  exact Fin.succ_ne_zero _ (LS (fun r:JA z _=>r.1.1.2) x)),
  prod_biUnion fun _ _ _ _ e=>disjoint_left.mpr fun _ x y=>by
   rcases mem_image.mp x,mem_image.mp y with ⟨⟨_,_,rfl⟩,_,_,h⟩
   exact e (Fin.succ_inj.mp (LS (·.1.1.2) h)).symm]
 exact LU _ (by split_ifs<;>simp) (prod_congr rfl fun _ _=>by
  rw[prod_image fun _ _ _ _ h=>LS (·.1.2.2) h];split_ifs<;>simp)
private theorem J2 (i j : Fin (t + 1)) (p : Bool) : (if p then i.succ else i.castSucc).succAbove
 j = if j = i then if p then i.castSucc else i.succ else (if p then i.castSucc else
 i.succ).succAbove j:=by
 cases p<;>simp only[LC,Fin.succAbove,Fin.lt_def,↓reduceIte,false_eq_true]<;>
  split_ifs<;>simp_all<;>lia
private def JB {α : Type} (f : ℕ → α) : ℕ → List α
 | 0 => []
 | d+1 => f d :: JB f d
private theorem J3 (hm : 1 ≤ t + z.toNat) : ∃ (b : (JI z (t + 2)).Base) (g : Fin (t + 2) ≃
 b.support), (∀ k, (g k).1 = JS k) ∧ IsCominuscule b (g 0) ∧ (∀ r, b.IsPos r ↔ 0 < Je ((JI
 z (t + 2)).root r)) ∧ (∀ (u : (JI z (t + 2)).weylGroup) r, b.IsPos (u.1.indexEquiv r) ↔ 0 <
 Je (Jq u (Jk r))) ∧ ∀ {u s d}, Ja (z := z) (m := t + 1) u s d → inversionSet b u =
 JF z s d ∧
   weylLength b u = J5 z (s, d) ∧ IsMinCosetRep b (g 0) u:=by
 let m:=t+1;let a:=@JS z t;let u0:=last m
 let bw (k i:Fin (t+2)):ℚ:=if k.1<t+2*z.toNat then if i≤k then 1 else 0
  else 2⁻¹*if k<u0∧i=u0 then -1 else 1
 have hw k j:JV (bw k) (Jk (a j))=if k=j then 1 else 0:= by
  have :=k.2;have :=j.2;dsimp only[a,JS];split_ifs<;>cases z<;>
   (rw[Jk,M9,Jp,Jt];simp only[Jb,JX,O,bw,u0,m,MD,
    Bool.toNat_true,Bool.toNat_false,Fin.le_iff_val_le_val,Fin.lt_def,LC,
    val_last] at *;split_ifs<;>norm_num<;>lia)
 have li (f:Bool):LinearIndependent ℚ ((if f then Jp else Jk) ∘ a):=
  Fintype.linearIndependent_iff.2 fun c h k=>by
   have e:=LS (JV (bw k)) h
   have d j:JV (bw k) ((if f then Jp else Jk) (a j)) =
    (if f=true∧(a j).1.1.1=(a j).1.1.2 then 2 else 1)*if k=j then 1 else 0:= by
    have o:=hw k j;cases f<;>simp only[Jk,M9,MD,true_and,false_and,
     ↓reduceIte,false_eq_true] at o ⊢<;>split_ifs at o ⊢<;>linarith
   simp only[MA,Function.comp_apply,M9,d,MD,mul_ite,MK,MM,
    Finset.sum_ite_eq,mem_univ,↓reduceIte,map_zero] at e;split_ifs at e<;>linarith
 have ai:Injective a:=fun _ _ h=>(li false).injective (LS Jk h)
 have lo (f:Bool):LinearIndepOn ℚ (if f then @Jp z (t+2) else Jk) (univ.image a):= by
  rw[coe_image,coe_univ];exact(linearIndepOn_univ_iff.2 (li f)).image_of_comp
 have cl (f:Bool) (r:JA z (t+2)) (hp:r.1.2.1=false) :
  (if f then Jp r else Jk r) ∈
  AddSubmonoid.closure ((if f then @Jp z (t+2) else Jk) '' univ.image a):= by
  set F:JA z _→_ :=if f then Jp else Jk;set C:=AddSubmonoid.closure (F '' univ.image a)
  have M k:F (a k)∈C:=AddSubmonoid.subset_closure ⟨_,mem_image_of_mem _ (mem_univ k),rfl⟩
  have B (i j:Fin (t+2)) (h:i.1≤j.1):Q i-Q j∈C:=
   Nat.le_induction (P:=fun k _=>∀ l,Q i-Q ⟨k,l⟩∈C)
    (fun _=>by simp[C.zero_mem])
    (fun k _ I l=>by
     have w:=C.add_mem (I (by lia)) (M ⟨k,by lia⟩)
     cases f<;>simpa[F,a,JS,show k<t+1 by lia,Jk,Jp,Jb,Fin.ext_iff,
      k.lt_succ_self.ne,O,MS] using w) j.1 h j.2
  have eu:a u0=if o:z=true then JX o u0 false else
   Jb (show ⟨t,by lia⟩<u0 from t.lt_succ_self) false false:= by
   dsimp only[a,JS,u0,val_last,m];rw[dif_neg (lt_irrefl _)]
  have K o i:F (JX o i false)∈C:= by
   convert C.add_mem (C.nsmul_mem (B i u0 (Nat.le_of_lt_succ i.2)) (1+f.toNat)) (M u0) using 1
   rw[eu,dif_pos o];cases f<;>simp[F,Jk,Jp,JX,O,two_smul]<;>module
  rcases r with ⟨⟨⟨i,j⟩,_,c⟩,hr⟩;dsimp only at hr hp;subst hp;rcases hr with l | ⟨o,rfl,e⟩
  · have :i.1<j.1∧j.1<t+2:=⟨l,j.2⟩;cases c
    · by_cases o:z=true∧f=false
      · convert C.add_mem (K o.1 i) (K o.1 j) using 1
        simp[o,F,Jk,Jp,l.ne,JX,O];module
      · convert C.add_mem (C.add_mem (B i ⟨t+z.toNat,by cases z<;>simp⟩
         (by cases z<;>simp<;>lia)) (B j u0 (Nat.le_of_lt_succ j.2))) (M u0) using 1
        have u1:(⟨t,by lia⟩:Fin (t+2))≠u0:=Fin.ne_of_val_ne t.lt_succ_self.ne
        have u2:(⟨t+1,by lia⟩:Fin (t+2))=u0:=rfl
        rw[eu];cases z<;>cases f<;>simp only[Bool.toNat_false,Bool.toNat_true,MQ,u1,
         u2,F,Jk,Jp,Jb,JX,l.ne,O,↓reduceDIte,↓reduceIte,
         false_eq_true,MF]<;>[module;module;exact(o ⟨rfl,rfl⟩).elim;module]
    · convert B i j l.le using 1;cases f<;>simp[Jk,Jp,l.ne,O,MS]
  · subst e;cases f<;>exact K o i
 have mc (f:Bool) r:(if f then Jp r else Jk r)∈AddSubmonoid.closure
  ((if f then @Jp z (t+2) else Jk) '' univ.image a) ∨
   -(if f then Jp r else Jk r)∈_ :=
  (Bool.eq_false_or_eq_true r.1.2.1).symm.imp (cl f r) fun h=>by
   convert cl f ⟨(r.1.1,!r.1.2.1,!r.1.2.2),r.2.imp id fun o=>⟨o.1,o.2.1,by simp[o.2.2]⟩⟩
    (by simp[h]) using 1
   cases f<;>rcases r with ⟨⟨_,_ | _,_ | _⟩,_⟩<;>simp[Jk,Jp,O]<;>abel
 let b:(JI z _).Base:=⟨univ.image a,lo false,lo true,mc false,mc true⟩
 let g:Fin (t+2) ≃ b.support:=ofBijective (fun k=>⟨a k,mem_image_of_mem _ (mem_univ k)⟩)
  ⟨fun _ _ h=>ai (Subtype.ext_iff.1 h),fun ⟨_,h⟩=>
   let ⟨k,_,e⟩:=mem_image.mp h;⟨k,LD e⟩⟩
 obtain ⟨cm,bp⟩:=J4 b (g 0) (JV (Q 0)) Je (fun s=>by
  obtain ⟨k,rfl⟩:=g.surjective s;rw[show Q 0=bw 0 from funext fun _=>by
   simp[bw,show 0<t+2*z.toNat by lia,Q,Pi.single_apply]]
  exact(hw 0 k).trans (by
   by_cases o:k=0;· subst o;simp
   rw[LO (Ne.symm o),LO fun h=>o (g.injective h)]))
  (fun r=>by
   change JV _ (Jk r)≤1;rw[Iw];rcases JG r 0 with e | e | e<;>linarith)
  fun s=>by obtain ⟨k,rfl⟩:=g.surjective s;change 0<Je (Jk (JS k))
            rw[Js];dsimp only[JS];split_ifs<;>rfl
 have wp (u:(JI z _).weylGroup) r:b.IsPos (u.1.indexEquiv r)↔0<Je (Jq u (Jk r))
  := by rw[bp,← Hom.root_weightMap_apply _ _ (f:=u.1.toHom)];rfl
 have il {u s d} (hu:Ja u s d):inversionSet b u=JF z s d ∧
  weylLength b u=J5 z (s,d)∧IsMinCosetRep b (g 0) u:= by
  have os (x:Bool) (k:Fin (t+2)):0<Je (O x•Q k)↔x=false:= by
   have :(k.1:ℚ)<t+2:= by exact_mod_cast k.2
   cases x<;>simp[Je,JU _ (Q _),Iw,O]<;>linarith
  have p1 {i j:Fin m} (l:i<j) c :
   0<Je (Jq u (Jk (Jb (z:=z) (Fin.succ_lt_succ_iff.2 l) false c))):= by
   rw[Jk,LO (by simp[Jb,l.ne]),one_smul,Jp,map_add,map_smul,map_smul]
   simp only[Jb,hu.2,MC,Jc,Iy (d.strictMono_succAbove l).ne,
    LM (d.strictMono_succAbove l),Jn];have :i.1<j.1∧j.1<m:=⟨l,j.2⟩;simp;lia
  have hI:inversionSet b u=JF z s d:=ext fun r=>by
   simp only[inversionSet,LK,mem_univ,true_and,wp,bp,
    show ∀ q,(JI z _).root q=Jk q from fun _=>rfl,Js,JF,mem_union,mem_biUnion,
    mem_image]
   rcases r with ⟨⟨⟨i,k⟩,x,c⟩,hr⟩;dsimp only at hr ⊢;rcases x,hr with ⟨_ | _,l | ⟨o,rfl,rfl⟩⟩
   · rw[or_iff_right fun h=>by
      split_ifs at h
      · have e:=mem_singleton.mp h;exact l.ne ((LS (fun q:JA z _=>q.1.1.1) e).trans
         (LS (fun q:JA z _=>q.1.1.2) e).symm)
      exact notMem_empty _ h]
     obtain ⟨j,rfl⟩:=Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt l)
     revert l;refine Fin.cases (fun l=> ?_) (fun q l=>iff_of_false
      (fun h=>h.2 (p1 (Fin.succ_lt_succ_iff.1 l) c)) fun ⟨_,_,_,h⟩=>
       q.succ_ne_zero (LS (fun y:JA z _=>y.1.1.1) h).symm) i
     refine .trans ?_ ⟨fun m=>⟨j,c,m,rfl⟩,fun ⟨w,x,m,h⟩=>by
      obtain rfl:w=j:=Fin.succ_inj.mp (LS (fun y:JA z _=>y.1.1.2) h)
      rwa [show c=x from (LS (fun y:JA z _=>y.1.2.2) h).symm]⟩
     rw[and_iff_right rfl,show Je (Jq u (Jk ⟨((0,j.succ),false,c),.inl l⟩)) =
      Je (O s•Q d+O (xor c (Jn z s j))•Q (d.succAbove j)) by
       simp[Jk,Jp,j.succ_ne_zero.symm,hu.1,hu.2,MC,Jc],
      Iy (d.succAbove_ne j).symm]
     have dl:d<d.succAbove j↔ ¬j.1<d.1:= by
      dsimp only[Fin.succAbove];split_ifs with q<;>
       simp only[Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at q ⊢<;>lia
     by_cases h:j.1<d.1<;>cases c<;>cases s<;>cases Jn z _ j<;>simp[dl,h]
   · rw[or_iff_left fun ⟨w,_,_,h⟩=>w.succ_ne_zero ((LS (fun y:JA z _=>y.1.1.2)
      h).trans (LS (fun y:JA z _=>y.1.1.1) h).symm)]
     have eh (q:Fin (t+2)):Jk ⟨((q,q),false,false),.inr ⟨o,rfl,rfl⟩⟩=Q q:= by
      simp only[Jk,Jp,O,↓reduceIte,false_eq_true,MF];module
     exact Fin.cases (by
      rw[eh,hu.1,os];cases s
      · exact iff_of_false (by simp) (by rw[dif_neg (by simp)];exact notMem_empty _)
      · exact iff_of_true (by simp) (by rw[dif_pos ⟨o,rfl⟩];exact mem_singleton_self _))
      (fun j=>by
       rw[eh,hu.2,os];cases s
       · exact iff_of_false (by simp[Jn,o]) (by rw[dif_neg (by simp)];exact notMem_empty _)
       · simp only[Jn,o,Bool.not_true,Bool.false_and,true_and,not_true_eq_false,and_false,
          ↓reduceDIte,false_iff];exact fun h=>j.succ_ne_zero
          (LS (fun y:JA z _=>y.1.1.1) (mem_singleton.mp h))) i
   all_goals exact iff_of_false (fun h=>Bool.noConfusion h.1) (not_or.mpr ⟨fun h=>by
    split_ifs at h;· exact Bool.noConfusion (LS (fun y:JA z _=>y.1.2.1)
     (mem_singleton.mp h))
    exact notMem_empty _ h,
    fun ⟨_,_,_,h⟩=>Bool.noConfusion (LS (fun y:JA z _=>y.1.2.1) h)⟩)
  refine⟨hI,?_,fun j hj=> ?_⟩
  · have e:=LS Multiplicative.toAdd (JD (z:=z) (fun _=>.ofAdd (1:ℕ)) s d)
    simp only[prod_const,toAdd_mul,toAdd_prod,toAdd_pow,toAdd_ofAdd,MD,MK] at e
    have rf:(range m).filter (· <d.1)=range d.1:= by ext;simp[m];lia
    have cf : #((range m).filter (¬· <d.1))=m-d.1:= by
     have :=card_filter_add_card_filter_not (s:=range m) (· <d.1)
     rw[rf,card_range,card_range] at this;lia
    have :d.1≤m:=Nat.le_of_lt_succ d.2
    rw[weylLength,hI,e,V rfl fun i _=>show Multiplicative.toAdd _ =
     if i.1<d.1 then 1 else 2*s.toNat by cases s<;>by_cases h:i.1<d.1<;>simp[h],
     sum_univ_eq_sum_range (fun k=>if k<d.1 then 1 else 2*s.toNat) m,sum_ite,sum_const,
     sum_const,rf,cf,card_range,smul_eq_mul,smul_eq_mul,mul_one]
    cases z<;>cases s<;>simp only[J5,and_self,and_false,false_and,↓reduceDIte,
     ↓reduceIte,false_eq_true,Bool.toNat_true,Bool.toNat_false,toAdd_ofAdd,toAdd_one,
     MK,MM]<;>lia
  · obtain ⟨k,rfl⟩:=g.surjective j
    obtain ⟨i,rfl⟩:=Fin.eq_succ_of_ne_zero fun e=>hj (e ▸ rfl)
    rw[wp];change 0<Je (Jq u (Jk (JS i.succ)));dsimp only[JS];split_ifs with k o
    · exact p1 (j:=⟨i.1+1,k⟩) i.1.lt_succ_self true
    · have w:=(os false (d.succAbove i)).mpr rfl
      rw[Jk,Jp];simpa[JX,O,hu.2,Jn,o] using w
    · have :1≤t∧i.1<t+1:=⟨by simpa[o] using hm,i.2⟩
      have :i.1=t:= by simp only[Fin.val_succ] at k;lia
      have l:(⟨t-1,by lia⟩:Fin m)<⟨t,by lia⟩:=Fin.mk_lt_mk.mpr (by lia)
      have e1:(⟨t,by lia⟩:Fin (t+2))=Fin.succ ⟨t-1,by lia⟩:=LB (by dsimp;lia)
      have e2:i.succ=Fin.succ ⟨t,by lia⟩:=LB (by dsimp;lia)
      simpa only[Jb,e1,e2] using p1 l false
 exact⟨b,g,fun _=>rfl,cm,bp,wp,il⟩
private theorem J9 {b : (JI z (t + 2)).Base} (g : Fin (t + 2) ≃ b.support) (gk : ∀ k, (g k).1
 = JS k) (wp : ∀ (u : (JI z (t + 2)).weylGroup) r, b.IsPos (u.1.indexEquiv r) ↔ 0 < Je
 (Jq u (Jk r))) (il : ∀ {u s d}, Ja (z := z) (m := t + 1) u s d → IsMinCosetRep b (g 0) u) :
  ∃ W : Bool × Fin (t + 2) ≃ {w // IsMinCosetRep b (g 0) w},(∀ q, Ja (z := z) (m := t + 1) (W q).1
    q.1
   q.2) ∧∀ s d, s = false ∨ z = false ∧ d = last (t + 1) → ∃ S : List b.support,(W (s, d)).1 =
   KU b S ∧ S.length = d.1 ∧
    ∀ x ∈ S, (g.symm x).1 < (if s then t else d.1) ∨ s = true ∧ x = g (last (t + 1)):=by
 let m:=t+1;let u0:=last m;have hz:z.toNat≤1:= by cases z<;>simp
 have sw (i j:Fin m):swap i.castSucc i.succ (i.castSucc.succAbove j)=i.succ.succAbove j:= by
  have e:=J2 i j false;rcases eq_or_ne j i with rfl | o;· simp
  have u:i.castSucc.succAbove j=i.succ.succAbove j:= by simpa[o] using e
  exact(swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _) (u.symm ▸ Fin.succAbove_ne _ _)).trans u
 have wl (r:JA z (t+2)) u x c k (h:Jq u x=O c•Q k) :
   Jq (ofIdx _ r*u) x=O (xor c ((J0 r).2 k))•Q ((J0 r).1 k):= by
  rw[Jq] at h ⊢;rw[Subgroup.coe_mul,map_mul,LinearEquiv.mul_apply,h,M9]
  exact(LS (O c• ·) ((J7 r).2 k)).trans (by rw[MC,Jc])
 have ac (i:Fin m):(g i.castSucc).1=Jb (Fin.castSucc_lt_succ (i:=i)) false true:= by
  rw[gk,JS,dif_pos (show i.castSucc.1<t+1 from i.2)]
 have lf {u s} (i:Fin m) (p:Bool) (h:Ja u s (if p then i.succ else i.castSucc)) :
   Ja (ofIdx _ (g i.castSucc).1*u) s (if p then i.castSucc else i.succ):=
  ⟨by rw[wl _ _ _ _ _ h.1,ac];cases p<;>simp[J0,Jb],
   fun j=>by rw[wl _ _ _ _ _ (h.2 j),ac];cases p
             exacts [by simp[J0,Jb,sw],by simp[J0,Jb,← sw]]⟩
 let P:=JB fun d=>g ⟨d%(t+2),mod_lt _ (by lia)⟩
 have lP d:(P d).length=d∧∀ x∈P d,d≤m→(g.symm x).1<d:= by
  induction d with
  | zero => simp[P,JB]
  | succ d I => exact⟨by simp[P,JB,I.1],fun _ o _=>(List.mem_cons.mp o).elim
     (by rintro rfl;simp[LQ (show d<t+2 by lia)])
     fun e=>by have :=I.2 _ e (by lia);lia⟩
 have wc x L:KU b (x :: L)=ofIdx _ x.1*KU b L:= by simp[KU]
 have hP d:∀ h:d<t+2,Ja (KU b (P d)) false ⟨d,h⟩:= by
  induction d with
  | zero => exact fun _=>⟨by simp[P,JB,KU,Jq,O],
     fun _=>by simp[P,JB,KU,Jq,Jn,O,Fin.zero_eta]⟩
  | succ d I =>
    intro l;have u:=lf ⟨d,by lia⟩ false (I (by lia))
    rwa [show P (d+1)=g (castSucc ⟨d,by lia⟩) :: P d by
     simp[P,JB,LQ (show d<t+2 by lia)],wc]
 let N0:=g u0 :: P (t+z.toNat)
 let N:ℕ→_ :=Nat.rec (KU b N0) fun r u=>ofIdx _ (g ⟨t-r,by lia⟩).1*u
 have hN r:r<t+2→Ja (N r) true ⟨m-r,by lia⟩:= by
  induction r with
  | zero =>
    have el:(⟨t+1,by lia⟩:Fin (t+2))=last (t+1):=rfl
    exact fun _=>⟨by
     change Jq (KU b N0) _=_;rw[wc,wl _ _ _ _ _ (hP _ (by lia)).1,gk]
     cases z<;>simp[u0,JS,val_last,m,J0,Jb,JX,el],
    fun j=>by
     change Jq (KU b N0) _=_;rw[wc,wl _ _ _ _ _ ((hP _ (by lia)).2 j),gk]
     have e:swap ⟨t,by lia⟩ (last (t+1)) ((⟨t,by lia⟩:Fin (t+2)).succAbove j) =
      (last (t+1)).succAbove j:=sw (last t) j
     have bj:(⟨t,by lia⟩:Fin (t+2)).succAbove j=last (t+1)↔j.1=t:= by
      have :=j.2;dsimp only[Fin.succAbove]
      split_ifs<;>simp[Fin.lt_def,Fin.ext_iff,val_last] at *;lia
     cases z<;>simp[u0,JS,val_last,m,J0,Jb,JX,Jn,el,
      Fin.succAbove_ne,e,bj]⟩
  | succ r I =>
    intro l;have ir:Ja (N r) true (Fin.succ ⟨t-r,by lia⟩):= by
     convert I (by lia) using 1;ext;simp only[Fin.val_succ,m];lia
    have u:=lf ⟨t-r,by lia⟩ true ir
    rw[show (⟨m-(r+1),by lia⟩:Fin (t+2))=castSucc ⟨t-r,by lia⟩ by
     ext;simp only[Fin.val_castSucc,m];lia]
    exact u
 let wf (q:Bool×Fin (t+2)):=if q.1 then N (m-q.2.1) else KU b (P q.2.1)
 have hk q:Ja (wf q) q.1 q.2:= by
  rcases q with ⟨_ | _,d⟩;· exact hP _ d.2
  have :=d.2;have u:=hN (m-d.1) (by lia)
  rwa [show (⟨m-(m-d.1),by lia⟩:Fin (t+2))=d by ext;dsimp[m];lia] at u
 refine⟨ofBijective (fun q=>⟨wf q,il (hk q)⟩) ⟨fun q v h=>by
   have hw:wf q=wf v:=LS Subtype.val h
   have e:O q.1•Q q.2=O v.1•Q v.2:= by rw[← (hk q).1,hw,(hk v).1]
   have eq2:q.2=v.2:= by_contra fun n=>by
    simpa[Q,Pi.single_apply,n,Jd.1] using congrFun e q.2
   exact Prod.ext (Jd.2 (by simpa[eq2,Q] using congrFun e v.2)) eq2,
  fun ⟨w,hw⟩=>by
   have cl:∃ (f:Perm _) (e:Fin (t+2)→Bool),(z=false→∏ k,O (e k)=1) ∧∀ k,Equiv.weightHom _ w.1
    (Q k)=O (e k)•Q (f k):=
    Subgroup.closure_induction (by rintro _ ⟨r,rfl⟩;exact⟨_,_,(J7 r).1,(J7 r).2⟩)
     ⟨1,fun _=>false,by simp[O],by simp[O]⟩
     (fun _ _ _ _ ⟨f,e,p,h⟩ ⟨y,d,q,l⟩=>⟨f*y,fun k=>xor (d k) (e (y k)),
      fun o=>by simp_rw[← Jc];rw[prod_mul_distrib,q o,ML,
       Equiv.prod_comp y (O <| e ·),p o],
      fun _=>by rw[map_mul,LinearEquiv.mul_apply,l,M9,h,MC,Jc];rfl⟩)
     (fun u _ ⟨f,e,p,h⟩=>⟨f⁻¹,fun k=>e (f⁻¹ k),
      fun o=>by rw[Equiv.prod_comp f⁻¹ (O <| e ·),p o],
      fun k=>by
       have q:=LS (O (e (f⁻¹ k))•Equiv.weightHom _ u⁻¹ ·) (h (f⁻¹ k))
       simp only[← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one,M9,MC,Jc,
        Bool.xor_self] at q
       simpa[O] using q.symm⟩) w.2
   rcases cl with ⟨s,e,pr,we⟩
   have ps (i:Fin m):0<Je (Jq w (Jk (JS (z:=z) i.succ))):= by
    simpa[wp,gk] using hw (g i.succ) fun h=>i.succ_ne_zero (g.injective h)
   have wm (o:z=true):e u0=false:= by
    have y:=ps (last t);have :((s u0).1:ℚ)<t+2:= by exact_mod_cast (s u0).2
    simp only[Jq,Fin.succ_last,show last m=u0 from rfl,JS,u0,val_last,m,lt_self_iff_false,
     ↓reduceDIte,o,Jk,Jp,JX,O,↓reduceIte,false_eq_true,MF,MB,M9,we,Je,
     JU _ (Q _),Iw] at y
    cases h:e u0;· rfl
    simp only[h,↓reduceIte,MD,Nat.cast_add,Nat.cast_ofNat] at y;linarith
   have mf k:∀ i:Fin t,t≤ i.1+k→s i.castSucc.succ<s i.succ.succ ∧
     e i.castSucc.succ=false:= by
    induction k with
    | zero => intro _ _;lia
    | succ k I =>
      intro i _;have o:=ps i.castSucc
      have ne1:i.castSucc.succ≠i.succ.succ:=Fin.ne_of_val_ne (by simp)
      rw[JS,dif_pos (by simp),Jk,LO (by simp[Jb,Fin.ext_iff]),one_smul,
       Jp,map_add,map_smul,map_smul] at o
      dsimp only[Jq,Jb] at o
      rw[show (⟨i.castSucc.succ.1+1,by simp⟩:Fin (t+2))=i.succ.succ from rfl,
       we,we,MC,MC,Jc,Jc,Iy (s.injective.ne ne1)] at o
      simp only[Bool.false_xor,Bool.true_xor] at o
      by_cases h:i.1+1<t
      · rw[show e i.succ.succ=false from (I ⟨i.1+1,h⟩ (by lia)).2] at o
        split_ifs at o with l;exacts [⟨l,o⟩,by simp at o]
      · have e2:i.succ.succ=u0:= by ext;simp[u0,val_last,m];lia
        cases z;swap
        · rw[e2,wm rfl] at o;split_ifs at o with l;exacts [⟨e2.symm ▸ l,o⟩,by simp at o]
        have y:=ps (last t)
        rw[Fin.succ_last,JS,dif_neg (by simp[val_last]),dif_neg (by simp),Jk,
         LO (by simp[Jb,Fin.ext_iff,val_last]),one_smul,Jp,map_add,
         map_smul,map_smul] at y
        dsimp only[Jq,Jb] at y
        rw[show (⟨t,by lia⟩:Fin (t+2))=i.castSucc.succ by ext;dsimp;lia,
         show last m=i.succ.succ from e2.symm,we,we,MC,MC,Jc,Jc,
         Iy (s.injective.ne ne1)] at y
        simp only[Bool.false_xor] at y
        split_ifs at o y with l;exacts [⟨l,o⟩,by simp[y] at o]
   have sk:(fun i:Fin m=>s i.succ)=(s 0).succAbove:=((Fin.strictMono_iff_lt_succ.mpr
     fun i=>(mf t i (by lia)).1).range_inj (Fin.strictMono_succAbove _)).mp (Set.ext fun _=>
    ⟨fun ⟨i,o⟩=>o ▸ Fin.exists_succAbove_eq (s.injective.ne i.succ_ne_zero),fun ⟨j,o⟩=>
     let ⟨i,h⟩:=Fin.eq_succ_of_ne_zero (show s.symm ((s 0).succAbove j)≠0 by
      simp[s.symm_apply_eq,Fin.succAbove_ne]);⟨i,by simp[← o,← h]⟩⟩)
   have fe (i:Fin m):Jq (wf (e 0,s 0)) (Q i.succ)=Jq w (Q i.succ):= by
    rw[(hk (e 0,s 0)).2 i,Jq,we,← congrFun sk i];congr 2
    by_cases l:i.1<t
    · exact(show Jn z (e 0) i=false by simp[Jn,m,show i.1≠t by lia]).trans
       (mf t ⟨i.1,l⟩ (by lia)).2.symm
    have il1:i=last t:= by ext;have :=i.2;simp[val_last];lia
    rw[il1];by_cases oz:z=true;· simpa[oz,Jn] using (wm oz).symm
    have zf:z=false:=LH.2 oz;have y:=pr zf
    rw[Fin.prod_univ_succ,Finset.prod_eq_single (last t) (fun j _ ne=>by
     have jl:j.1<t:= by have :=j.2;simp[Fin.ext_iff,val_last] at ne;lia
     simpa[O] using LS O (mf t ⟨j.1,jl⟩ (by lia)).2) (by simp),Jc] at y
    have ey:=Jd.2 (y.trans (show (1:ℚ)=O false from rfl))
    revert ey;cases e 0<;>cases e (last t).succ<;>simp[zf,Jn,val_last]
   exact⟨(e 0,s 0),LD (J1 (Fin.cases ((hk (e 0,s 0)).1.trans (we 0).symm) fe))⟩⟩,
  hk,fun s d hs=>
  ⟨if s then N0 else P d.1,?_,?_,fun x c=> ?_⟩⟩
 · dsimp only[ofBijective_apply,wf];rcases hs with rfl | ⟨rfl,rfl⟩;· rfl
   cases s<;>simp[N,N0,u0,val_last,m]
 · rcases hs with rfl | ⟨rfl,rfl⟩;· simp[(lP _).1]
   cases s<;>simp[N0,(lP _).1,val_last]
 · have :=d.2;rcases hs with rfl | ⟨rfl,rfl⟩;· simpa using (lP _).2 x c (by lia)
   cases s<;>simp only[N0,↓reduceIte,false_eq_true,List.mem_cons,true_and,
    false_and,or_false,val_last] at c ⊢
   exacts [(lP _).2 x c (by lia),c.symm.imp_left fun h=>(lP _).2 x h (by lia)]
private theorem z5 (q : Bool × Fin (t + 2)) {d k : ℕ} (d1 : d + 1 = J5 z q)
 (lk : k + 1 ≤ J5 z q) : ∑ y ∈ univ.filter (J5 z (m := t + 1) · + 1 = J5 z q),
 (if z && q.1 && !y.1 then (2 : ℚ) else 1) *
 ((if t + 1 < J5 z y ∧ d - k ≤ t + 1 then 2 else 1 : ℤ) : ℚ) =
 ((if t + 1 < J5 z q ∧ d - k ≤ t + 1 then 2 else 1 : ℤ) : ℚ):=by
 let m:=t+1;let u0:=last m;set S:=univ.filter (J5 z · +1=J5 z q);have :=q.2.2
 have dlt:d<2*m+z.toNat:= by rcases q with ⟨_ | _,_⟩<;>cases z<;>simp[J5,m] at d1 ⊢<;>lia
 have memS x:x∈S↔J5 z x=d:= by simp only[S,LK,mem_univ,true_and,← d1,Nat.add_right_cancel_iff]
 by_cases o:z=false∧d=m
 · have hS:S={(false,u0),(true,u0)}:=ext fun ⟨x,y⟩=>by
    rw[memS,o.1,o.2];have :=y.2;cases x<;>simp[J5,Fin.ext_iff,u0,val_last,m];lia
   have e1:J5 false (true,u0)=t+1:= by simp[J5,u0,val_last,m];lia
   rw[hS,sum_pair (by simp),← d1,o.1,o.2,e1]
   simp[J5,u0,val_last,m,show m-k≤t+1 by lia];norm_num
 · have bd1:d≤t+z.toNat→d<t+2:=fun h=>by cases z<;>simp at h<;>lia
   have bd:¬d≤t+z.toNat→2*m+z.toNat-d<t+2:=fun h=>by cases z<;>simp[m] at o dlt h ⊢<;>lia
   let y0:Bool×Fin (t+2):=
    if h:d≤t+z.toNat then (false,⟨d,bd1 h⟩) else (true,⟨2*m+z.toNat-d,bd h⟩)
   have hS:S={y0}:=ext fun ⟨x,y⟩=>by
    rw[memS,mem_singleton,Prod.ext_iff,LC];have :=y.2;dsimp only[y0]
    split_ifs with h<;>cases x<;>cases z<;>simp[J5,m] at o dlt h ⊢<;>lia
   rw[hS,sum_singleton,← d1];by_cases h:d≤t+z.toNat
   · have nd:¬t+1<d:= by cases z<;>simp at h<;>lia
     rw[show y0=(false,⟨d,bd1 h⟩) from dif_pos h]
     simp only[J5,Bool.not_false,Bool.and_true,false_eq_true,nd,false_and,↓reduceIte,Int.cast_one,
      MK]
     have fn (u:¬t+1<d+1):¬(t+1<d+1∧d-k≤t+1):=fun x=>u x.1
     rcases q with ⟨_ | _,q2⟩
     · have :=q2.2;rw[if_neg (fn (by dsimp[J5] at d1;lia))];simp
     · have :=q2.2;dsimp only[J5,m] at d1;cases z
       · simp only[Bool.toNat_false,MQ] at d1 h;rw[if_neg (fn (by lia))];simp
       · simp only[Bool.toNat_true] at d1 h;rw[if_pos (show t+1<d+1∧d-k≤t+1 by lia)];norm_num
   · have ed:2*(t+1)+z.toNat-(2*m+z.toNat-d)=d:= by dsimp[m];lia
     have gt:t+1<d:= by cases z<;>simp[m] at o h<;>lia
     rw[show y0=(true,⟨2*m+z.toNat-d,bd h⟩) from dif_neg h]
     simp only[J5,Bool.not_true,Bool.and_false,false_eq_true,↓reduceIte,ML,ed,
      gt,show t+1<d+1 by lia,true_and]
private theorem JQ (hm : 1 ≤ t + z.toNat) {b : (JI z (t + 2)).Base} (g : Fin (t + 2) ≃
 b.support) (gk : ∀ k, (g k).1 = JS k) (bp : ∀ r, b.IsPos r ↔ 0 < Je ((JI z (t + 2)).root
 r)) (W : Bool × Fin (t + 2) ≃ {w // IsMinCosetRep b (g 0) w}) (hk : ∀ q, Ja (z := z) (m := t + 1)
   (W q).1
 q.1 q.2)
  (wl : ∀ q, weylLength b (W q).1 = J5 z q) (q : Bool × Fin (t + 2)) (k : ℕ)
  (lk : k ≤ J5 z q) :
  linearCombination ℚ ((X : Polynomial ℚ) ^ weylLength b ·) (I9 b (univ.erase (g 0))
   ((KD b (JV (Q 0)) ^ k) (single (W q).1 1))) =
   ((if t + 1 < J5 z q ∧ J5 z q - k ≤ t + 1 then 2 else 1 : ℤ) : ℚ) • X ^ (J5 z q - k) :=
 by
 let m := t + 1; let u0 := last m; let E0 : Dual ℚ _ := JV (n := t + 2) (Q 0)
 have wr (r : JA z (t + 2)) u j : Jq (u * ofIdx _ r) (Q j) =
   O ((J0 r).2 j) • Jq u (Q ((J0 r).1 j)):=by
  rw[Jq,Subgroup.coe_mul,map_mul,LinearEquiv.mul_apply,← M9,← (J7 r).2];rfl
 have kq {v x} (h:Ja (z:=z) (m:=t+1) v x.1 x.2):v=(W x).1:=
  J1 (Fin.cases (h.1.trans (hk x).1.symm) fun i=>(h.2 i).trans ((hk x).2 i).symm)
 induction k generalizing q with
 | zero =>
   have pm:A1 b (univ.erase (g 0)) (W q).1:=fun j h=>(W q).2 j (mem_erase.mp h).1
   simp only[MV,End.one_apply,I9,M5,MF,
    LM pm,wl q,Nat.sub_zero,LO (show ¬(t+1<J5 z q∧J5 z q≤t+1) by lia),
    Int.cast_one]
 | succ k I =>
   let d:=J5 z q-1;have d1:d+1=J5 z q:= by lia
   have st:=JO b (g 0) W E0 (fun j ne=>by
    obtain ⟨l,rfl⟩:=g.surjective j
    obtain ⟨i,rfl⟩:=Fin.eq_succ_of_ne_zero fun e=>ne (e ▸ rfl)
    have n1:(0:Fin (t+2))≠i.succ:=i.succ_ne_zero.symm
    change JV (Q 0) (Jp (g i.succ).1)=0;rw[gk,Iw,JS]
    split_ifs with h1 oz
    · simp[Jp,Jb,Q,n1]
    · simp[Jp,JX,Q,n1]
    · have :1≤t:= by cases z;exacts [by simpa using hm,(oz rfl).elim]
      have n3:(0:Fin (t+2))≠⟨t,by lia⟩:=Fin.ne_of_val_ne (by dsimp;lia)
      simp[Jp,Jb,Q,n1,n3])
    (fun x y=>if z&&x.1&&!y.1 then 2 else 1) (fun {x y} e=>by
     rw[wl x,wl y] at e;have :=x.2.2;have :=y.2.2
     by_cases o:z=true∧x.1=true∧y.1=false
     · obtain ⟨rfl,hx,hy⟩:=o;obtain ⟨rfl,rfl⟩:x=(true,u0)∧y=(false,u0):= by
        simp[J5,hx,hy,Prod.ext_iff,Fin.ext_iff,u0,val_last,m] at e ⊢;lia
       exact⟨JX rfl 0 false,(bp _).mpr ((Js _).mpr rfl),kq ⟨by
         rw[wr];simp[J0,JX,(hk (true,u0)).1,O],
        fun _=>by rw[wr];simp[J0,JX,(hk (true,u0)).2,Jn,O]⟩,by
        change JV (Q 0) (Jp _)=2;rw[Iw];norm_num[Jp,JX,O,Q]⟩
     · let p:Bool:=y.2<x.2;let i:Fin m:=⟨min x.2.1 y.2.1,by
        rcases x,y with ⟨⟨_ | _,_⟩,⟨_ | _,_⟩⟩<;>cases z<;>simp[J5,m] at e o ⊢<;>lia⟩
       let c:=xor (!x.1) (Jn z y.1 i)
       have u:x.2=(if p then i.succ else i.castSucc)∧y.2=(if p then i.castSucc else i.succ)
         ∧ xor c (Jn z x.1 i)=!y.1∧(x.1=y.1∨i=last t):= by
        have vp:p=true↔y.2.1<x.2.1:=
         (show p=true↔y.2<x.2 by simp[p]).trans Fin.lt_def
        dsimp only[i,c];cases hp:p<;>rcases x,y with ⟨⟨_ | _,_⟩,⟨_ | _,_⟩⟩<;>
         cases z<;>simp[hp,J5,Jn,Fin.ext_iff,val_last,m] at vp e o ⊢<;>lia
       refine⟨Jb i.succ_pos false c,(bp _).mpr ((Js _).mpr rfl),kq ?_,by
        change JV (Q 0) (Jp _)=_;rw[Iw]
        cases z<;>cases hx1:x.1<;>cases hy1:y.1<;>
         simp[hx1,hy1,Jp,Jb,O,Q,i.succ_ne_zero.symm] at o ⊢⟩
       have hx:Ja (W x).1 x.1 (if p then i.succ else i.castSucc):=u.1 ▸ hk x
       rw[u.2.1];refine⟨?_,fun j=> ?_⟩<;>(rw[wr];dsimp only[J0,Jb])
       · have u3:=u.2.2.1
         simp only[swap_apply_left,hx.2,MC,Jc,J2 i i p,↓reduceIte]
         congr 2;revert u3;cases c<;>cases Jn z x.1 i<;>cases y.1<;>simp
       · rcases eq_or_ne j i with rfl | ne
         · simp only[swap_apply_right,hx.1,MC,Jc,c]
           cases p<;>cases x.1<;>cases Jn z y.1 i<;>simp
         · have ts:Jn z x.1 j=Jn z y.1 j:= by
            rcases u.2.2.2 with h | hi;· rw[h]
            rw[hi] at ne;simp[Jn,Fin.ext_iff,val_last] at ne ⊢;lia
           have ap:=J2 i j p;simp[j.succ_ne_zero,ne,swap_apply_of_ne_of_ne,hx.2,ap,
            O,ts]) q k
   simp only[wl] at st;rw[st,V rfl fun y h=>by
    have :=(LK.1 h).2;rw[I y (by lia),MC,show J5 z y-k=d-k by lia],
    ← sum_smul,show J5 z q-(k+1)=d-k by lia]
   exact LS (· •X^_) (z5 q d1 lk)
private theorem JR : card (JA z (t + 2)) = 2 * (t + 2) * (t + 2 - 1 + z.toNat):=by
 have p:2*card {q:Fin (t+2)×Fin (t+2) // q.1<q.2}=(t+2)*(t+1):= by
  rw[Fintype.card_congr ⟨fun q=>(⟨q.1.2,q.1.1.1,q.2⟩:Σ j:Fin (t+2),Fin j.1),fun s=>⟨(⟨s.2.1,
   s.2.2.trans s.1.2⟩,s.1),s.2.2⟩,fun _=>rfl,fun _=>rfl⟩]
  simp only[Fintype.card_sigma,Fintype.card_fin,sum_univ_eq_sum_range (·) (t+2),
   sum_range_id]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (t+2)).two_dvd
 rw[Fintype.card_congr ⟨fun r:JA z (t+2)=>if l:r.1.1.1<r.1.1.2 then
  Sum.inl ((⟨r.1.1,l⟩:{q:Fin (t+2)×_ // q.1<q.2}),r.1.2) else
  .inr (⟨(r.1.1.1,r.1.2.1),(r.2.resolve_left l).1⟩:{_q:Fin (t+2)×Bool // z=true}),
  Sum.elim (fun q=>Jb q.1.2 q.2.1 q.2.2) fun q=>JX q.2 q.1.1 q.1.2,
  fun ⟨⟨⟨_,_⟩,_,_⟩,h⟩=>by
   dsimp only at h ⊢;rcases h with l | ⟨_,rfl,rfl⟩
   exacts [by rw[dif_pos l];rfl,by rw[dif_neg (lt_irrefl _)];rfl],
  by rintro (⟨⟨⟨_,_⟩,l⟩,_,_⟩ | ⟨⟨_,_⟩,_⟩)
     exacts [dif_pos l,dif_neg (lt_irrefl _)]⟩,Fintype.card_sum,
  show Fintype.card (_×Bool×Bool)=2*(2*Fintype.card _) by simp;ring,p]
 cases z<;>simp<;>ring
private theorem JP {a u : ℕ} (l : u < a) (h : u + 1 < a) (k : Fin a) : (swap (⟨u, l⟩ : Fin a) ⟨u
 + 1, h⟩ k).1 = if k.1 = u then u + 1 else if k.1 = u + 1 then u else k.1:=by
 by_cases h1:k.1=u<;>by_cases h2:k.1=u+1
 · lia
 · rw[show k=⟨u,l⟩ from LB h1,swap_apply_left];simp
 · rw[show k=⟨u+1,h⟩ from LB h2,swap_apply_right];simp
 · rw[swap_apply_of_ne_of_ne (Fin.ne_of_val_ne h1) (Fin.ne_of_val_ne h2),LO h1,LO h2]
private theorem Jm (r : JA z (t + 2)) (c : ℚ) (k : Fin (t + 2)) : IF (JI z (t + 2))
 r (c • JV (Q k)) = (c * O ((J0 r).2 k)) • JV (Q ((J0 r).1 k)) :=
 (show _ = c • JV (Q k - JV (Q k) (Jp r) • Jk r) from LinearMap.ext fun x =>
  by simp only [IF, M4, LN, map_sub, M9, MD]
     change c * _ - c * JV (Q k) (Jp r) * JV (Jk r) x = _; ring).trans
  (by rw [(J7 r).2, M9, MC])
private theorem Jf {b : (JI z (t + 2)).Base} (g : Fin (t + 2) ≃ b.support) (gk : ∀ k, (g
 k).1 = JS k) {s : Bool} {d : Fin (t + 2)} (hs : s = false ∨ z = false ∧ d = last (t + 1))
 {S : List b.support} (lS : S.length = d.1) (mx : ∀ x ∈ S, (g.symm x).1 < (if s then t else d.1) ∨
 s = true ∧ x = g (last (t + 1))) (x : b.support) (c : x ∈ S) : ∃ q : Perm (Fin (S.length +
 1)), ∀ k : Fin (S.length + 1), IF (JI z (t + 2)) x.1 (O (s && (k.1 = t + 1)) • JV
 (Q (⟨k.1, k.2.trans_le (lS ▸ d.2)⟩ : Fin (t + 2)))) = O (s && ((q k).1 = t + 1)) • JV
 (Q (⟨(q k).1, (q k).2.trans_le (lS ▸ d.2)⟩ : Fin (t + 2))):=by
 have :=d.2;let u:=min (g.symm x).1 t;have hx0:=mx x c
 let bd (k:Fin (S.length+1)):Fin (t+2):=⟨k.1,k.2.trans_le (lS ▸ d.2)⟩
 have fl (j:Fin (t+1)) (v:Bool) (k:Fin (S.length+1)) : IF (JI z (t+2)) (Jb
  (Fin.castSucc_lt_succ (i:=j)) false v) (O (s&&(k.1=t+1))•JV (Q (bd k))) =O (xor
  (s&&(k.1=t+1)) ((k.1=j.1∨k.1=j.1+1)&&!v)) •
    JV (Q (swap j.castSucc j.succ (bd k))):= by
  rw[Jm,Jc];dsimp only[J0,Jb]
  simp only[Bool.false_xor,LC,Fin.val_castSucc,Fin.val_succ,bd]
 have ul:u<S.length:= by
  rcases hx0 with hx | ⟨rfl,rfl⟩
  · rcases hs with rfl | ⟨_,rfl⟩<;>simp[u,lS,val_last] at hx ⊢;lia
  · obtain ⟨_,rfl⟩:=hs.resolve_left (by simp);simp[u,lS,val_last]
 let g0:Perm (Fin (S.length+1)):=swap ⟨u,by lia⟩ ⟨u+1,by lia⟩
 refine⟨g0,fun k=> ?_⟩
 have gv:(g0 k).1=if k.1=u then u+1 else if k.1=u+1 then u else k.1:=
  JP (by lia) (by lia) k
 rcases hx0 with hx | ⟨os,ex⟩
 · have lt:u<t+1:= by lia
   have eg:g.symm x=castSucc ⟨u,lt⟩:=
    LB (Nat.min_eq_left (by cases s<;>simp at hx<;>lia)).symm
   have xj:x.1=Jb (Fin.castSucc_lt_succ (i:=⟨u,lt⟩)) false true:= by
    rw[← g.apply_symm_apply x,gk,eg,JS,dif_pos (show (castSucc ⟨u,lt⟩).1<t+1 from lt)]
   have ek:swap (castSucc ⟨u,lt⟩) (Fin.succ ⟨u,lt⟩) (bd k)=bd (g0 k):=
    LB ((JP (a:=t+2) (u:=u) (by lia) (by lia) (bd k)).trans gv.symm)
   rw[xj,fl,ek];refine LS (O · •_) ?_
   simp only[Bool.not_true,Bool.and_false,Bool.xor_false]
   cases s;· rfl
   have ut1:u<t:= by simp at hx;dsimp[u];lia
   simp only[Bool.true_and,gv]
   by_cases a:k.1=u<;>by_cases h:k.1=u+1<;>simp[a,h]<;>lia
 · obtain ⟨oz,_⟩:=hs.resolve_left (by simp[os])
   have ut:u=t:= by simp[u,ex,val_last]
   have xj:x.1=Jb (Fin.castSucc_lt_succ (i:=⟨t,by lia⟩)) false false:= by
    rw[ex,gk,JS,dif_neg (by simp[val_last]),dif_neg (by simp[oz])]
   have ek:swap (castSucc ⟨t,by lia⟩) (Fin.succ ⟨t,by lia⟩) (bd k)=bd (g0 k):=
    LB ((JP (a:=t+2) (u:=t) (by lia) (by lia) (bd k)).trans (by rw[gv,ut]))
   rw[xj,fl,ek];refine LS (O · •_) ?_
   simp only[os,Bool.not_false,Bool.and_true,Bool.true_and,gv,ut]
   by_cases a:k.1=t<;>by_cases h:k.1=t+1<;>simp[a,h]
private theorem Jl (i : Fin (t + 1)) (c : Bool) : (JI z (t + 2)).root' (Jb i.succ_pos
 false c) = JV (Q 0) + O c • JV (Q i.succ):=by
 change JV (Jk _)=_;cases c<;>simp[Jk,Jp,Jb,O,i.succ_ne_zero.symm]
private theorem Jg {b : (JI z (t + 2)).Base} (g : Fin (t + 2) ≃ b.support) (gk : ∀ k, (g
 k).1 = JS k) {w : (JI z (t + 2)).weylGroup} {s : Bool} {d : Fin (t + 2)} (iv : inversionSet
 b w = JF z s d) (ld : weylLength b w = J5 z (s, d)) (lw : weylLength b w < t + 2) {S : List
   b.support} (eW
 : w = KU b S) (lS : S.length = d.1) (mx : ∀ x ∈ S, (g.symm x).1 < (if s then t else d.1) ∨ s
 = true ∧ x = g (last (t + 1))) (hp : ∀ k ≤ J5 z (s, d), linearCombination ℚ ((X :
 Polynomial ℚ) ^ weylLength b ·) (I9 b (univ.erase (g 0)) ((KD b (JV (Q 0)) ^ k)
 (single w 1))) = ((if t + 1 < J5 z (s, d) ∧ J5 z (s, d) - k ≤ t + 1 then 2 else 1 : ℤ) : ℚ)
 • X ^ (J5 z (s, d) - k)) : matherPolynomial b (g 0) w = ∑ j ∈ range (weylLength b w + 1), C
   (((weylLength b w + 1).choose
 (j + 1) : ℕ) : ℤ) * X ^ j:=by
 let m:=t+1;let u0:=last m;have :=d.2
 have hs:s=false∨z=false∧d=u0:= by
  cases s<;>cases z<;>simp[J5,m,u0,Fin.ext_iff,val_last] at ld lw ⊢<;>lia
 have dS:J5 z (s,d)=d.1:= by
  rcases hs with rfl | ⟨rfl,rfl⟩<;>simp[J5,u0,val_last,m];lia
 let F (k:Fin (S.length+1)):Dual ℚ (Fin (t+2)→ℚ):=
  O (s&&(k.1=m))•JV (Q ⟨k.1,by lia⟩)
 let fm (i:Fin S.length):Fin m:=⟨i.1,by lia⟩
 have pI {R:Type} [CommMonoid R] (f:JA z (t+2)→R):∏ r∈JF z s d,f r =
  ∏ i:Fin S.length,f (Jb (fm i).succ_pos false (!Jn z s (fm i))):= by
  rw[JD,dif_neg (by rcases hs with rfl | ⟨rfl,_⟩<;>simp),ML]
  refine Eq.trans (b:=∏ i∈univ.filter (fun i:Fin m=>i.1<d.1),f (Jb i.succ_pos false (!Jn z s
   i))) ?_
   (prod_nbij fm (by simp[fm,← lS]) (fun _ _ _ _=>LB ∘ Fin.mk.inj)
   (fun i h=>⟨⟨i.1,by have :=(LK.1 h).2;lia⟩,mem_univ _,rfl⟩) fun _ _=>rfl).symm
  rw[prod_filter];refine prod_congr rfl fun i _=> ?_
  rcases hs with rfl | ⟨_,rfl⟩;· simp
  have lt1:i.1<u0.1:= by simpa[u0,val_last,m] using i.2
  rw[LM lt1,LM lt1]
 have pr2 {R:Type} [CommRing R] [Module ℚ R] (f:Dual ℚ (Fin (t+2)→ℚ) →ₗ[ℚ] R) : ∏ r∈JF z
  s d,(1+f ((JI z _).root' r)) =
   ∏ i:Fin S.length,(1+f (F 0-F i.succ)):= by
  rw[pI];refine prod_congr rfl fun i _=>LS (1+f ·) ?_
  rw[Jl (fm i)];dsimp only[F,fm,Fin.val_zero,Fin.val_succ]
  rcases hs with rfl | ⟨rfl,rfl⟩;· simp[Jn,O,MS]
  cases s<;>by_cases h:i.1=t<;>simp[Jn,m,h,O,MS]
 have iv2:inversionSet b (KU b S)=JF z s d:=eW ▸ iv
 have eq2:=(LS (fun A=>∏ r∈A,(1+KC b ((JI z _).root' r))) iv2).trans (pr2 (KC b))
 have hr2:weylLength b (KU b S)=S.length:= by rw[← eW,ld,dS,lS]
 rw[ld,dS,← lS,eW,J6 b (g 0) ((S.length+1).choose ·) (fun _=>1) (F 0)
  ((LS (JW b (KU b S)) eq2).trans (JK b S F hr2 (Jf g gk hs lS mx)))
  fun k lk=>by
   rw[← eW];simpa[F,show 0≠m by lia,O,lS,dS,show ¬t+1<d.1 by lia] using
    hp k (by lia)]
 exact V rfl fun j h=>by
  have :=LL.1 h
  rw[ML,← choose_symm (show j+1≤S.length+1 by lia),
   show S.length+1-(j+1)=S.length-j by lia]
private theorem JE (z : Bool) (n : ℕ) (hn : 3 ≤ n + z.toNat) : let D := 2 * n - (2 - z.toNat)
 ∃ (_ : Nonempty (JA z n)) (_ : (JI z n).IsIrreducible) (b : (JI z n).Base) (p :
  b.support), Fintype.card b.support = n ∧card (JA z n) = 2 * n * (n - 1 + z.toNat) ∧(z
  = true → ∃ i j : b.support, (JI z n).pairingIn ℤ i.1 j.1 = -2) ∧ IsCominuscule b p ∧Nat.card
  {w // IsMinCosetRep b p w} = 2 * n ∧ (z = false → ∃ u v, u ≠ v ∧ IsMinCosetRep b p u
    ∧IsMinCosetRep b p v ∧ weylLength b u = n - 1 ∧
  weylLength b v = n - 1) ∧(∃ w, IsMinCosetRep b p w ∧ weylLength b w = D ∧ matherPolynomial b p w
    = ∑ j ∈ range (D + 1),
   C ((if j < n then 2 else 1) * Jj (2 * n + z.toNat) (D - j)) * X ^ j) ∧
  ∀ w, IsMinCosetRep b p w → weylLength b w < n → matherPolynomial b p w = ∑ j ∈
   range (weylLength b w + 1), C (((weylLength b w + 1).choose (j + 1) : ℕ) : ℤ) * X ^ j:=by
 obtain ⟨t,rfl⟩:∃ t,n=t+2:=⟨n-2,by cases z<;>simp at hn<;>lia⟩
 let m:=t+1;let u0:=last m;have hm:1≤t+z.toNat := by lia
 obtain ⟨b,g,gk,cm,bp,wp,il⟩:=J3 (z:=z) hm
 obtain ⟨W,hk,wS⟩:=J9 g gk wp fun h=>(il h).2.2
 have hp:=JQ hm g gk bp W hk fun q=>(il (hk q)).2.1
 let E i:Dual ℚ _ :=JV (n:=t+2) (Q i)
 have eD:2*(t+2)-(2-z.toNat)=2*m+z.toNat := by cases z<;>simp[m]<;>lia
 refine⟨⟨JS 0⟩,J8 hm,b,g 0,by simp[Fintype.card_congr g.symm],JR,
  fun o=>⟨g ⟨t,by lia⟩,g u0,Int.cast_injective (α:=ℚ)
   (((JI z _).algebraMap_pairingIn ℤ ..).trans (by
    rw[gk,gk];change JV (Jk (JS _)) (Jp (JS _))=_
    have v1:Jp (JS (z:=z) u0)=O false•Q u0+O false•Q u0:= by
     rw[JS,dif_neg (by simp[u0,val_last,m]),dif_pos o];rfl
    have ne1:u0≠⟨t,by lia⟩:=Fin.ne_of_val_ne (by simp[u0,val_last,m])
    have e2:(⟨t+1,by lia⟩:Fin (t+2))=u0:=rfl
    rw[v1,Jt,JS,dif_pos (by dsimp;lia)]
    simp[Jk,Jp,Jb,O,Q,ne1,ne1.symm,e2];norm_num))⟩,
  cm,by simp[Nat.card_congr W.symm,Nat.card_eq_fintype_card],
  fun o=>⟨_,_,fun e=>by simpa using W.injective (LD e),(W (false,u0)).2,
                        (W (true,u0)).2,(il (hk _)).2.1,
                        by simp[(il (hk _)).2.1,J5,o,u0,val_last,m];lia⟩,
  ⟨(W (true,0)).1,(W _).2,by simp[(il (hk _)).2.1,eD,J5,m],by
   have pr1 {R:Type} [CommRing R] [Module ℚ R] (f:Dual ℚ (Fin (t+2)→ℚ) →ₗ[ℚ] R) : ∏ r∈JF
    z true (0:Fin (t+2)),(1+f ((JI z _).root' r)) =
     (if z then 1+f (E 0) else 1)*∏ i:Fin m,
      ((1+f (E 0)-f (E i.succ))*(1+f (E 0)+f (E i.succ))):= by
    rw[JD];refine LU _ ?_ (prod_congr rfl fun i _=> ?_)
    · cases z;· simp
      simp only[and_self,↓reduceDIte,↓reduceIte];refine LS (1+f ·) ?_
      change JV (Jk _)=_;simp[JX,Jk,Jp,O,E];module
    · simp only[Fin.val_zero,Nat.not_lt_zero,↓reduceIte]
      rw[Jl i true,Jl i false];simp[E,O,← MS,← MO,
       add_sub_assoc]
   have iv1:inversionSet b (W (true,0)).1=JF z true 0:=(il (hk (true,0))).1
   have wl1:weylLength b (W (true,0)).1=2*m+z.toNat := by
    simp[(il (hk (true,0))).2.1,J5,m]
   have ht:=JL z b E (fun s=>⟨_,fun k=>if (J0 s.1).2 k then -1 else 1,
    fun _=>by dsimp only;split_ifs<;>simp,
    fun k=>by simpa[O,apply_ite,E] using Jm s.1 1 k⟩) wl1
   have eq1:=(LS (fun A=>∏ r∈A,(1+KC b ((JI z _).root' r))) iv1).trans (pr1 (KC b))
   rw[eD,show 2*(t+2)+z.toNat=2*m+z.toNat+2 by dsimp[m];ring]
   exact J6 b (g 0) (D:=2*m+z.toNat) (Jj (2*m+z.toNat+2))
    (fun j=>if j<t+2 then 2 else 1) (E 0)
    ((LS (JW b (W (true,0)).1) eq1).trans ht) fun k lk=>by
     simpa[J5,m,Nat.lt_succ_iff,show t+1<2*(t+1)+z.toNat by lia] using
      hp (true,0) k (by simpa[J5,m] using lk)⟩,
  fun w hw lw=> ?_⟩
 obtain ⟨⟨s,d⟩,ew⟩:=W.surjective ⟨w,hw⟩;obtain rfl:w=_ :=(LS Subtype.val ew).symm
 have ld:=(il (hk (s,d))).2.1
 have hs:s=false∨z=false∧d=u0:= by
  have :=d.2;cases s<;>cases z<;>
   simp[J5,m,u0,Fin.ext_iff,val_last] at ld lw ⊢<;>lia
 obtain ⟨S,eW,lS,mx⟩:=wS s d hs;exact Jg g gk (il (hk (s,d))).1 ld lw eW lS mx (hp (s,d))
end RS
/-- Mather polynomials for the non-simply-laced cominuscule odd quadric `Q^{2 n - 1} = B_n / P_1`
(`n >= 2`): the top Schubert variety is strictly positive and unimodal, is log-concave if and
only if `n = 2`, and fails internal log-concavity at the unique index `j = n` for all `n >= 3`;
every sub-middle Schubert variety (`l(w) < n`) has binomial log-concave Mather polynomial. -/
theorem typeB_odd_quadric_mather_classification (n : ℕ) (hn : 2 ≤ n) :
 ∃ (ι M N : Type) (_ : Fintype ι) (_ : Nonempty ι) (_ : AddCommGroup M) (_ : Module ℚ M)
  (_ : AddCommGroup N) (_ : Module ℚ N) (P : RootPairing ι ℚ M N) (_ : P.IsRootSystem)
  (_ : P.IsCrystallographic) (_ : P.IsReduced) (_ : P.IsIrreducible) (b : P.Base) (p : b.support),
  Fintype.card b.support = n ∧ Fintype.card ι = 2 * n ^ 2 ∧
  (∃ i j : b.support, P.pairingIn ℤ i.1 j.1 = -2) ∧ IsCominuscule b p ∧
  Nat.card {w : P.weylGroup // IsMinCosetRep b p w} = 2 * n ∧ (∃ wTop : P.weylGroup,
   IsMinCosetRep b p wTop ∧ weylLength b wTop = 2 * n - 1 ∧ (∀ j : ℕ, j ≤ 2 * n - 1 →
    (matherPolynomial b p wTop).coeff j = (if j < n then 2 else 1) *
     quadricChernCoeff (2 * n + 1) (2 * n - 1 - j)) ∧ HasPositiveCoeffs (2 * n - 1)
    (matherPolynomial b p wTop) ∧ IsUnimodal (2 * n - 1) (matherPolynomial b p wTop) ∧
   (IsLogConcave (2 * n - 1) (matherPolynomial b p wTop) ↔ n = 2) ∧ (3 ≤ n → ∀ j : ℕ, 1 ≤ j →
    j + 1 ≤ 2 * n - 1 → ((matherPolynomial b p wTop).coeff j ^ 2 <
     (matherPolynomial b p wTop).coeff (j - 1) * (matherPolynomial b p wTop).coeff (j + 1) ↔
     j = n))) ∧ (∀ w : P.weylGroup, IsMinCosetRep b p w → weylLength b w < n →
   matherPolynomial b p w = ∑ j ∈ Finset.range (weylLength b w + 1), Polynomial.C
    (((weylLength b w + 1).choose (j + 1) : ℕ) : ℤ) * Polynomial.X ^ j ∧ HasPositiveCoeffs
    (weylLength b w) (matherPolynomial b p w) ∧ IsLogConcave (weylLength b w)
    (matherPolynomial b p w) ∧ IsUnimodal (weylLength b w) (matherPolynomial b p w)) := by
 obtain ⟨i1,i2,b,p,cb,cr,h2,cm,nc,_,⟨w,m,l,e⟩,s⟩:=JE true n (by simp;lia)
 have c j (h:j≤2*n-1):(matherPolynomial b p w).coeff j =
   (if j<n then 2 else 1)*Jj (2*n+1) (2*n-1-j):= by
  simp only[e,Bool.toNat_true,show 2*n-(2-1)=2*n-1 from rfl,
   Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_ite,MK,
   MM,Finset.sum_ite_eq,LL,LM (Nat.lt_succ_of_le h)]
 exact⟨_,_,_,inferInstance,i1,inferInstance,inferInstance,inferInstance,inferInstance,_,
  inferInstance,inferInstance,inferInstance,i2,b,p,cb,by simpa[show n-1+1=n by lia,
   sq,MI] using cr,h2 rfl,cm,nc,⟨w,m,l,c,
    by simpa using Ji true n (Nat.succ_le_succ hn) c⟩,
  fun u h o=>⟨s u h o,JT (s u h o)⟩⟩
/-- Explicit top Mather polynomial `6 + 18 x + 26 x^2 + 11 x^3 + 5 x^4 + x^5` of the smooth
five-dimensional odd quadric `OG(1, 7) = B_3 / P_1`, which is strictly positive and unimodal
but fails log-concavity at `j = 3` (`11^2 = 121 < 130 = 26 * 5`). -/
theorem typeB3_og17_top_matherPolynomial :
 ∃ (ι M N : Type) (_ : Fintype ι) (_ : Nonempty ι) (_ : AddCommGroup M) (_ : Module ℚ M)
  (_ : AddCommGroup N) (_ : Module ℚ N) (P : RootPairing ι ℚ M N) (_ : P.IsRootSystem)
  (_ : P.IsCrystallographic) (_ : P.IsReduced) (_ : P.IsIrreducible) (b : P.Base) (p : b.support)
  (wTop : P.weylGroup), Fintype.card b.support = 3 ∧ IsCominuscule b p ∧ IsMinCosetRep b p wTop ∧
  weylLength b wTop = 5 ∧ matherPolynomial b p wTop = 6 + 18 * Polynomial.X +
   26 * Polynomial.X ^ 2 + 11 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 4 + Polynomial.X ^ 5 ∧
  HasPositiveCoeffs 5 (matherPolynomial b p wTop) ∧ IsUnimodal 5 (matherPolynomial b p wTop) ∧
  ¬ IsLogConcave 5 (matherPolynomial b p wTop) := by
 obtain ⟨i1,i2,b,p,cb,_,_,cm,_,_,⟨w,m,l,e⟩,_⟩:=JE true 3 (by simp)
 obtain ⟨u,v,k,_⟩:=Ji true 3 (by simp) (f:=matherPolynomial b p w) fun j h=>by
  simp only[e,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_ite,
   MK,MM,Finset.sum_ite_eq,LL,LM (Nat.lt_succ_of_le h)]
 exact⟨_,_,_,inferInstance,i1,inferInstance,inferInstance,inferInstance,inferInstance,_,
  inferInstance,inferInstance,inferInstance,i2,b,p,w,cb,cm,m,l,by
   simp only[e,Jj,Bool.toNat_true,show 2*3-(2-1)=5 from rfl,Finset.sum_range_succ,
    Finset.sum_range_zero];norm_num[quadricChernCoeff,Nat.choose,Polynomial.C_eq_intCast],
  u,v,mt k.mp (by simp)⟩
/-- Mather polynomials for the minuscule even quadric `Q^{2 n - 2} = D_n / P_1` (`n >= 3`): there
are two distinct middle-dimensional Schubert classes of length `n - 1`; the top Schubert variety
is strictly positive and unimodal, is log-concave if and only if `n = 3`, and fails internal
log-concavity at the unique index `j = n` for all `n >= 4`; every Schubert variety of length
`l(w) < n` has binomial log-concave Mather polynomial. -/
theorem typeD_even_quadric_mather_classification (n : ℕ) (hn : 3 ≤ n) :
 ∃ (ι M N : Type) (_ : Fintype ι) (_ : Nonempty ι) (_ : AddCommGroup M) (_ : Module ℚ M)
  (_ : AddCommGroup N) (_ : Module ℚ N) (P : RootPairing ι ℚ M N) (_ : P.IsRootSystem)
  (_ : P.IsCrystallographic) (_ : P.IsReduced) (_ : P.IsIrreducible) (b : P.Base) (p : b.support),
  Fintype.card b.support = n ∧ Fintype.card ι = 2 * n * (n - 1) ∧ IsCominuscule b p ∧
  Nat.card {w : P.weylGroup // IsMinCosetRep b p w} = 2 * n ∧ (∃ wPos wNeg : P.weylGroup,
   wPos ≠ wNeg ∧ IsMinCosetRep b p wPos ∧ IsMinCosetRep b p wNeg ∧ weylLength b wPos = n - 1 ∧
   weylLength b wNeg = n - 1) ∧ (∃ wTop : P.weylGroup, IsMinCosetRep b p wTop ∧
   weylLength b wTop = 2 * n - 2 ∧ (∀ j : ℕ, j ≤ 2 * n - 2 → (matherPolynomial b p wTop).coeff j =
    (if j < n then 2 else 1) * quadricChernCoeff (2 * n) (2 * n - 2 - j)) ∧
   HasPositiveCoeffs (2 * n - 2) (matherPolynomial b p wTop) ∧ IsUnimodal (2 * n - 2)
    (matherPolynomial b p wTop) ∧ (IsLogConcave (2 * n - 2) (matherPolynomial b p wTop) ↔ n = 3) ∧
   (4 ≤ n → ∀ j : ℕ, 1 ≤ j → j + 1 ≤ 2 * n - 2 → ((matherPolynomial b p wTop).coeff j ^ 2 <
    (matherPolynomial b p wTop).coeff (j - 1) * (matherPolynomial b p wTop).coeff (j + 1) ↔
     j = n))) ∧ (∀ w : P.weylGroup, IsMinCosetRep b p w → weylLength b w < n →
   matherPolynomial b p w = ∑ j ∈ Finset.range (weylLength b w + 1), Polynomial.C
    (((weylLength b w + 1).choose (j + 1) : ℕ) : ℤ) * Polynomial.X ^ j ∧ HasPositiveCoeffs
    (weylLength b w) (matherPolynomial b p w) ∧ IsLogConcave (weylLength b w)
    (matherPolynomial b p w) ∧ IsUnimodal (weylLength b w) (matherPolynomial b p w)) := by
 obtain ⟨i1,i2,b,p,cb,cr,_,cm,nc,d,⟨w,m,l,e⟩,s⟩:=JE false n hn
 have c j (h:j≤2*n-2):(matherPolynomial b p w).coeff j =
   (if j<n then 2 else 1)*Jj (2*n) (2*n-2-j):= by
  simp only[e,Bool.toNat_false,Nat.add_zero,Nat.sub_zero,Polynomial.finsetSum_coeff,
   Polynomial.coeff_C_mul,
   Polynomial.coeff_X_pow,mul_ite,MK,MM,Finset.sum_ite_eq,LL,
   LM (Nat.lt_succ_of_le h)]
 exact⟨_,_,_,inferInstance,i1,inferInstance,inferInstance,inferInstance,inferInstance,_,
  inferInstance,inferInstance,inferInstance,i2,b,p,cb,cr,cm,nc,d rfl,
  ⟨w,m,l,c,Ji false n hn c⟩,fun u h o=>⟨s u h o,JT (s u h o)⟩⟩
end

end

end Arxiv200604842

/-- Disproof of Conjecture 9.9(a) (published Conjecture 8.9(a)) of Leonardo C. Mihalcea and Rahul
Singh (`arXiv:2006.04842`): not every Schubert variety in a cominuscule space has a unimodal Mather
polynomial. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2006_04842.main) :=
  Arxiv200604842.not_mihalceaSinghUnimodalityConjecture
