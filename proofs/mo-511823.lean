import OMAStatements.S_mo_511823

/-!
# Compression by arbitrary trace in a commuting-square subfactor
Source: Keshab Bakshi, https://mathoverflow.net/questions/511823
Credit: @mjkang-estrella (Codex)

Take the upper strip P ⊂ M of the given grid. We prove that it realizes
pPp ⊂ pMp for every nonzero projection p in P.

* Separated pairs of horizontal Jones projections give commuting matrix
  units in P. Fill their complementary projections by repeating the
  construction, obtaining unital copies of matrices of any size in P
  which commute with any prescribed finite stage of M.
* Use separate copies of sizes 2^i and ceil(t 2^i) at each stage i. A
  partial isometry moves the corresponding cut to a later copy, leaving
  the old operators behind as full matrix coefficients. The final supports
  of the successive products decrease to a projection of trace t.
* Compare that limit with p. The resulting maps stabilize on each finite
  stage and preserve the normalized trace. The reverse matrix coefficient
  formula gives density in both corners.

The corner description of the Jones tunnel is recalled in the statement.
-/

noncomputable section
open Filter Topology
open OMA.S_mo_511823
namespace Corner511
variable {M : Type} [CStarAlgebra M] {τ : Tr M}

section Elementary

private lemma normOfTriple {x : M} (h : x * star x * x = x) : ‖x‖ ≤ 1 := by
  have e : IsStarProjection (star x * x) := by
    constructor
    · change (star x * x) * (star x * x) = _
      rw [mul_assoc, ← mul_assoc x, h]
    · change star (star x * x) = _
      simp
  have k := IsStarProjection.norm_le _ e
  rw [CStarRing.norm_star_mul_self] at k
  nlinarith

private lemma projTriple {p : M} (hp : Proj p) : p * star p * p = p := by
  rw [hp.1, hp.2, hp.2]

private lemma traceSep (hτ : TraceState τ) {x y : M} (h : ∀ a, τ (a * x) = τ (a * y)) :
    x = y := by
  apply sub_eq_zero.mp
  apply hτ.faithful
  simp [traceSq, mul_sub, h]

private lemma traceSubZero (hτ : TraceState τ) {x : M} {p : ℕ → M}
    (hp : ∀ n, Proj (p n)) (ht : Tendsto (fun n ↦ (τ (p n)).re) atTop (𝓝 0))
    (hx : ∀ n, x * p n = x) : x = 0 := by
  apply hτ.faithful
  apply le_antisymm _ (hτ.positive x)
  have hlim := (ht.const_mul (‖x‖ ^ 2))
  rw [mul_zero] at hlim
  refine ge_of_tendsto' hlim (fun n ↦ ?_)
  have hb := hτ.opBound x (p n)
  rw [hx n] at hb
  simpa [traceSq, (hp n).1, (hp n).2] using hb

private lemma weakL {x : ℕ → M} {y : M} (h : Weak τ x y) (c : M) :
    Weak τ (fun n ↦ c * x n) (c * y) := by
  intro a b
  simpa only [mul_assoc] using h (a * c) b

private lemma weakR {x : ℕ → M} {y : M} (h : Weak τ x y) (c : M) :
    Weak τ (fun n ↦ x n * c) (y * c) := by
  intro a b
  simpa only [mul_assoc] using h a (c * b)

private lemma weakStar (hτ : TraceState τ) {x : ℕ → M} {y : M} (h : Weak τ x y) :
    Weak τ (fun n ↦ star (x n)) (star y) := by
  intro a b
  have hs := (h (star b) (star a)).star
  simpa only [← hτ.realStar, star_mul, star_star, mul_assoc] using hs

private lemma weakEq (hτ : TraceState τ) {x z : ℕ → M} {y w : M}
    (h : Weak τ x y) (k : Weak τ z w) (he : ∀ᶠ n in atTop, x n = z n) : y = w := by
  apply traceSep hτ
  intro a
  have hlim := (h a 1).congr' (show (fun n ↦ τ (a * x n * 1)) =ᶠ[atTop]
      (fun n ↦ τ (a * z n * 1)) from he.mono fun _ e ↦ by dsimp only; rw [e])
  simpa using tendsto_nhds_unique hlim (k a 1)

private lemma weakConst (hτ : TraceState τ) {x : ℕ → M} {y w : M}
    (h : Weak τ x y) (he : ∀ᶠ n in atTop, x n = w) : y = w :=
  weakEq hτ h (show Weak τ (fun _ ↦ w) w from fun _ _ ↦ tendsto_const_nhds) he

private lemma weakComm (hτ : TraceState τ) {x : ℕ → M} {y z : M}
    (h : Weak τ x y) (hc : ∀ n, Commute z (x n)) : Commute z y :=
  weakEq hτ (weakL h z) (weakR h z) (Eventually.of_forall hc)

private lemma weakTrace {x : ℕ → M} {y : M} (h : Weak τ x y) :
    Tendsto (fun n ↦ τ (x n)) atTop (𝓝 (τ y)) := by
  simpa using h 1 1

private lemma projCompl {p : M} (hp : Proj p) : Proj (1-p) := by
  constructor
  · simp [hp.1]
  · simp [sub_mul, mul_sub, hp.2]

private lemma projProduct {p q : M} (hp : Proj p) (hq : Proj q) (hc : Commute p q) :
    Proj (p*q) := by
  constructor
  · rw [star_mul, hp.1, hq.1, hc.eq]
  · rw [← mul_assoc, ← hc.right_comm, hp.2, mul_assoc, hq.2]

private lemma sqBoundAdd (hτ : TraceState τ) (x y : M) :
    traceSq τ (x+y) ≤ 2 * traceSq τ x + 2 * traceSq τ y := by
  have ht := hτ.positive (x-y)
  simp only [traceSq, star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub,
    map_add, map_sub, Complex.add_re, Complex.sub_re] at ht ⊢
  linarith

private lemma sqStar (hτ : TraceState τ) (x : M) : traceSq τ (star x) = traceSq τ x := by
  simp only [traceSq, star_star, hτ.cyclic x]

private lemma sqSqueeze (hτ : TraceState τ) {v : M} (hv : v * star v * v = v) (x : M) :
    traceSq τ (v*x*star v) ≤ traceSq τ x := by
  have hle (a : M) : traceSq τ (v*a) ≤ traceSq τ a := by
    refine (hτ.opBound v a).trans (mul_le_of_le_one_left (hτ.positive a) ?_)
    nlinarith [normOfTriple hv, norm_nonneg v]
  rw [← sqStar hτ, star_mul, star_star]
  exact (hle _).trans ((sqStar hτ _).le.trans (hle _))

end Elementary

section Units

variable {I J : Type} [DecidableEq I] [DecidableEq J]

structure MU (u : I → I → M) : Prop where
  adj : ∀ i j, star (u i j) = u j i
  mul : ∀ i j k l, u i j * u k l = if j = k then u i l else 0

def Full [Fintype I] (u : I → I → M) := ∑ i, u i i = 1

def Comm (x : M) (u : I → I → M) := ∀ i j, Commute x (u i j)

def Cross (u : I → I → M) (v : J → J → M) := ∀ i j, Comm (u i j) v

variable {u : I → I → M} {v : J → J → M}

private lemma MU.triple (h : MU u) (i j) :
    u i j * star (u i j) * u i j = u i j := by
  simp [h.adj, h.mul]

private lemma MU.diag (h : MU u) (i) : Proj (u i i) := by
  exact ⟨h.adj i i, by simp [h.mul]⟩

private lemma MU.trace_eq (h : MU u) (hτ : TraceState τ)
    {x : M} (hx : Comm x u) (i j : I) : τ (x * u i i) = τ (x * u j j) := by
  have he : u i i = u i j * u j i := by simp [h.mul]
  rw [he, ← mul_assoc, hτ.cyclic, ← mul_assoc, ← (hx j i).eq, mul_assoc]
  simp [h.mul]

private lemma MU.trFull [Fintype I] (h : MU u) (hu : Full u) (hτ : TraceState τ)
    {x : M} (hx : Comm x u) (i : I) :
    τ x = (Fintype.card I : ℂ) * τ (x * u i i) := by
  calc
    _ = ∑ j : I, τ (x * u j j) := by
      rw [← map_sum, ← Finset.mul_sum, hu, mul_one]
    _ = ∑ _j : I, τ (x * u i i) := Finset.sum_congr rfl fun j _ ↦ h.trace_eq hτ hx j i
    _ = _ := by simp

omit [DecidableEq I] [DecidableEq J] in
private lemma Cross.symm (huv : Cross u v) : Cross v u :=
  fun a b c d ↦ (huv c d a b).symm

private lemma MU.tensor (hu : MU u) (hv : MU v) (hc : Cross u v) :
    MU (fun a b : I × J ↦ u a.1 b.1 * v a.2 b.2) := by
  constructor
  · intro a b
    rw [star_mul, hu.adj, hv.adj, (hc b.1 a.1 b.2 a.2).eq]
  · rintro ⟨i,j⟩ ⟨k,l⟩ ⟨m,n⟩ ⟨r,s⟩
    dsimp only
    rw [← mul_assoc, ← (hc m r j l).right_comm, mul_assoc (u i k * u m r),
      hu.mul, hv.mul]
    by_cases h : k = m <;> by_cases h' : l = n <;> simp [h, h']

private lemma MU.restrict (hu : MU u) (f : J ↪ I) :
    MU (fun i j ↦ u (f i) (f j)) := by
  exact ⟨fun i j ↦ hu.adj _ _, fun i j k l ↦ by simp only [hu.mul, EmbeddingLike.apply_eq_iff_eq]⟩

private lemma MU.diagSum [Fintype I] (h : MU u) (i j) :
    (∑ k, u k k) * u i j = u i j ∧ u i j * (∑ k, u k k) = u i j := by
  simp [Finset.sum_mul, Finset.mul_sum, h.mul]

private lemma MU.totalProj [Fintype I] (h : MU u) : Proj (∑ k, u k k) := by
  exact ⟨by simp [star_sum, h.adj], by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (h.diagSum i i).1⟩

omit [DecidableEq I] in
private lemma Comm.sum [Fintype I] {x : M} (hx : Comm x u) :
    Commute x (∑ i, u i i) :=
  Commute.sum_right _ _ _ fun i _ ↦ hx i i

omit [DecidableEq I] in
private lemma sumMem {P : Alg M} [Fintype I] {a : I → M} (h : ∀ i, a i ∈ P) :
    (∑ i, a i) ∈ P := Subalgebra.sum_mem P.toSubalgebra fun i _ ↦ h i

end Units

section Pairs

private lemma pairUnits {B : Alg M} {e f : M} {δ : ℝ}
    (h₀ : 0 < δ) (h₁ : δ < 1)
    (he : Proj e) (hf : Proj f) (heB : e ∈ B) (hfB : f ∈ B)
    (h : e * f * e = (δ : ℂ) • e) :
    ∃ u : Bool → Bool → M, MU u ∧ u false false = e ∧
      (∀ i j, u i j ∈ B) ∧
      ∀ z, Commute z e → Commute z f → Comm z u := by
  let r := (Real.sqrt (δ * (1 - δ)))⁻¹
  let b := (1-e)*f*e
  let v := (r : ℂ) • b
  have hc : Proj (1-e) := projCompl he
  have hb : b * e = b := by simp [b, mul_assoc, he.2]
  have hfb : f * b = f*e - (δ : ℂ) • (f*e) := by
    unfold b
    rw [sub_mul, one_mul, sub_mul, h, mul_sub, ← mul_assoc, hf.2, mul_smul_comm]
  have hbe : e * v = 0 := by
    have : e * (1-e) = 0 := by simp [mul_sub, he.2]
    rw [show v = (r : ℂ) • ((1-e)*f*e) from rfl, mul_smul_comm, ← mul_assoc, ← mul_assoc,
      this, zero_mul, zero_mul, smul_zero]
  have hve : v * e = v := by simp [v, hb]
  have hst : star b * b = ((δ * (1 - δ) : ℝ) : ℂ) • e := by
    have c : (1-e)*b = b := by
      unfold b
      rw [← mul_assoc, ← mul_assoc, hc.2]
    have sb : star b = e*(f*(1-e)) := by simp [b, he.1, hf.1]
    rw [sb, mul_assoc, mul_assoc, c, hfb, mul_sub, mul_smul_comm, ← mul_assoc, h,
      smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  have hv : star v * v = e := by
    have hrr : r*r*(δ*(1-δ)) = 1 := by
      have hpos : 0 < δ * (1-δ) := by positivity
      rw [show r*r = (δ*(1-δ))⁻¹ by
        unfold r
        rw [← mul_inv, ← pow_two, Real.sq_sqrt hpos.le], inv_mul_cancel₀ hpos.ne']
    have hr : (r : ℂ) * ((r : ℂ) * ((δ * (1 - δ) : ℝ) : ℂ)) = 1 := by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hrr, Complex.ofReal_one]
    unfold v
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
      mul_smul_comm, hst, smul_smul, smul_smul, mul_assoc, hr, one_smul]
  let a : Bool → M := fun i ↦ if i then v else e
  have ha : ∀ i, a i * e = a i := by rintro (_|_) <;> simp [a, he.2, hve]
  have ha' : ∀ i j : Bool, star (a i) * a j = if i=j then e else 0 := by
    have av : star v * e = 0 := by simpa [he.1] using congrArg star hbe
    rintro (_|_) (_|_) <;> simp [a, he.1, he.2, hbe, av, hv]
  have hmem : ∀ i, a i ∈ B := by
    rintro (_|_)
    · exact heB
    · exact B.smul_mem (mul_mem (mul_mem (sub_mem (one_mem _) heB) hfB) heB) _
  refine ⟨fun i j ↦ a i * star (a j), ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · intro i j
    simp
  · intro i j k l
    rw [← mul_assoc, mul_assoc (a i), ha']
    by_cases h : j=k <;> simp [h, ha]
  · show e * star e = e
    rw [he.1, he.2]
  · exact fun i j ↦ mul_mem (hmem i) (star_mem (hmem j))
  · intro z hz hfz
    have aux (y : M) (hey : Commute y e) (hfy : Commute y f) (i : Bool) :
        Commute y (a i) := by
      cases i
      · exact hey
      · exact ((((Commute.one_right y).sub_right hey).mul_right hfy).mul_right hey).smul_right _
    have hsz : Commute (star z) e := by simpa [he.1] using hz.star_star
    have hsf : Commute (star z) f := by simpa [hf.1] using hfz.star_star
    intro i j
    apply (aux z hz hfz i).mul_right
    simpa using (aux (star z) hsz hsf j).star_star

end Pairs

section Reservoir

variable {I : Type} [DecidableEq I]
variable {A B : Alg M} {S : Set M} {α : ℝ}

/-- A corner matrix family in B, commuting with A and with all specified
operators. Its diagonal has relative trace α over A. -/
structure Part (τ : Tr M) (A B : Alg M) (S : Set M) (α : ℝ) (u : I → I → M) : Prop where
  mu : MU u
  mem : ∀ i j, u i j ∈ B
  inside : ∀ x ∈ S, Comm x u
  overA : ∀ x ∈ A, Comm x u
  weight : ∀ x ∈ A, ∀ i : I, τ (x * u i i) = (α : ℂ) * τ x

structure Reservoir (τ : Tr M) (F : ℕ → Alg M) (S : Set M) (δ : ℝ) : Prop where
  mono : Monotone F
  pos : 0 < δ
  pair : ∀ n, ∃ u : Bool → Bool → M, Part τ (F n) (F (n+1)) S δ u

variable {F : ℕ → Alg M} {δ : ℝ}

private lemma Reservoir.part (h : Reservoir τ F S δ) (m n : ℕ) :
    ∃ u : Fin (m+1) → Fin (m+1) → M, Part τ (F n) (F (n+m)) S (δ^m) u := by
  induction m with
  | zero =>
    refine ⟨fun _ _ ↦ 1, ⟨⟨?_, ?_⟩, fun _ _ ↦ one_mem _,
       fun x _ _ _ ↦ Commute.one_right x, fun x _ _ _ ↦ Commute.one_right x, ?_⟩⟩
    · simp
    · intro i j k l
      simp [show j = k from Fin.ext (by omega)]
    · simp
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := h.pair (n+m)
    obtain ⟨f⟩ : Nonempty (Fin (m+2) ↪ Fin (m+1) × Bool) :=
      Function.Embedding.nonempty_of_card_le (by simp; omega)
    have hc : Cross u v := fun i j ↦ hv.overA _ (hu.mem i j)
    refine ⟨fun i j ↦ u (f i).1 (f j).1 * v (f i).2 (f j).2,
      ⟨(hu.mu.tensor hv.mu hc).restrict f, ?_, ?_, ?_, ?_⟩⟩
    · intro i j
      rw [← Nat.add_assoc]
      exact mul_mem (h.mono (Nat.le_succ (n+m)) (hu.mem _ _)) (hv.mem _ _)
    · exact fun x hx i j ↦ (hu.inside x hx _ _).mul_right (hv.inside x hx _ _)
    · exact fun x hx i j ↦ (hu.overA x hx _ _).mul_right
        (hv.overA x (h.mono (Nat.le_add_right n m) hx) _ _)
    · intro x hx i
      rw [← mul_assoc, hv.weight _ (mul_mem (h.mono (Nat.le_add_right n m) hx) (hu.mem _ _)),
        hu.weight _ hx, pow_succ, Complex.ofReal_mul]
      ring

private lemma Reservoir.arbitrary (h : Reservoir τ F S δ) [Fintype I] (n : ℕ) :
    ∃ u : I → I → M, Part τ (F n) (F (n + Fintype.card I)) S (δ^(Fintype.card I)) u := by
  obtain ⟨v, hv⟩ := h.part (Fintype.card I) n
  obtain ⟨f⟩ : Nonempty (I ↪ Fin (Fintype.card I + 1)) :=
    Function.Embedding.nonempty_of_card_le (by simp)
  exact ⟨fun i j ↦ v (f i) (f j), hv.mu.restrict f, fun i j ↦ hv.mem _ _,
    fun x hx i j ↦ hv.inside x hx _ _, fun x hx i j ↦ hv.overA x hx _ _,
    fun x hx i ↦ hv.weight x hx _⟩

/-- Each i gets infinitely many disjoint pairs of adjacent Jones projections. -/
def slot (i j : ℕ) := 3 * Nat.pair i j

def Tests (e : ℕ → M) (i : ℕ) : Set M :=
  {z | ∀ j, Commute z (e (slot i j)) ∧ Commute z (e (slot i j + 1))}

private lemma slotNext (i j : ℕ) : slot i j + 3 ≤ slot i (j+1) := by
  have : Nat.pair i j < Nat.pair i (j+1) := Nat.pair_lt_pair_right i (Nat.lt_succ_self j)
  unfold slot
  omega

private lemma slotMono (i : ℕ) : Monotone (slot i) :=
  monotone_nat_of_le_succ fun j ↦ by have := slotNext i j; omega

private lemma slotStart (i j : ℕ) : i ≤ slot i j := by
  have := Nat.left_le_pair i j
  unfold slot
  omega

variable {A₀ A₁ : ℕ → Alg M} {e : ℕ → M}

structure Tower (τ : Tr M) (A₀ A₁ : ℕ → Alg M) (e : ℕ → M) (δ : ℝ) : Prop where
  pos : 0 < δ
  ltOne : δ < 1
  inc : ∀ j, A₀ j ≤ A₁ j
  lo : ∀ j, Basic τ (A₀ j) (A₀ (j+1)) (A₀ (j+2)) (e j) δ
  hi : ∀ j, Basic τ (A₁ j) (A₁ (j+1)) (A₁ (j+2)) (e j) δ
  jones : ∀ j, e j * e (j+1) * e j = (δ : ℂ) • e j

private lemma Tower.loMono (g : Tower τ A₀ A₁ e δ) : Monotone A₀ :=
  monotone_nat_of_le_succ fun i ↦ (g.lo i).ab

private lemma Tower.hiMono (g : Tower τ A₀ A₁ e δ) : Monotone A₁ :=
  monotone_nat_of_le_succ fun i ↦ (g.hi i).ab

private lemma Tower.commutes (g : Tower τ A₀ A₁ e δ) {x : M} {i j : ℕ}
    (hx : x ∈ A₁ i) (hij : i ≤ j) : Commute x (e j) :=
  ((g.hi j).commutes x (g.hiMono hij hx)).symm

private lemma Tower.reservoir (g : Tower τ A₀ A₁ e δ) (hτ : TraceState τ) (i : ℕ) :
    Reservoir τ (fun j ↦ A₀ (slot i j)) (Tests e i) δ := by
  refine ⟨g.loMono.comp (slotMono i), g.pos, ?_⟩
  intro j
  let k := slot i j
  have hke : e k ∈ A₀ (slot i (j+1)) :=
    g.loMono (show k+2 ≤ slot i (j+1) from (Nat.le_succ _).trans (slotNext i j)) (g.lo k).mem
  have hkf : e (k+1) ∈ A₀ (slot i (j+1)) :=
    g.loMono (slotNext i j) (g.lo (k+1)).mem
  obtain ⟨u, hu, hbase, hm, hc⟩ := pairUnits g.pos g.ltOne (g.lo k).proj
    (g.lo (k+1)).proj hke hkf (g.jones k)
  have hcu : ∀ x ∈ A₀ k, Comm x u := fun x hx ↦ hc x
    (g.commutes (g.inc k hx) le_rfl) (g.commutes (g.inc k hx) (Nat.le_succ k))
  refine ⟨u, hu, hm, fun z hz ↦ hc z (hz j).1 (hz j).2, hcu, ?_⟩
  intro x hx l
  rw [hu.trace_eq hτ (hcu x hx) l false, hbase, (g.lo k).markov _ ((g.lo k).ab hx)]

private lemma Tower.tests_early (g : Tower τ A₀ A₁ e δ) {x : M} {i j : ℕ}
    (hx : x ∈ A₁ j) (hji : j ≤ i) : x ∈ Tests e i :=
  fun l ↦ ⟨g.commutes hx (hji.trans <| slotStart i l),
    g.commutes hx ((hji.trans <| slotStart i l).trans (Nat.le_succ _))⟩

private lemma Tower.tests_disjoint (g : Tower τ A₀ A₁ e δ) {i k : ℕ}
    (hne : i ≠ k) (l : ℕ) :
    e (slot i l) ∈ Tests e k ∧ e (slot i l + 1) ∈ Tests e k := by
  have hdist (j : ℕ) : slot i l + 3 ≤ slot k j ∨ slot k j + 3 ≤ slot i l := by
    have h : Nat.pair i l ≠ Nat.pair k j := fun e ↦ hne (Nat.pair_eq_pair.mp e).1
    unfold slot
    omega
  have hc (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (j : ℕ) :
      Commute (e (slot i l + a)) (e (slot k j + b)) := by
    rcases hdist j with h|h
    · exact g.commutes (g.hi _).mem (by omega)
    · exact (g.commutes (g.hi _).mem (by omega)).symm
  exact ⟨fun j ↦ ⟨hc 0 0 (by decide) (by decide) j, hc 0 1 (by decide) (by decide) j⟩,
    fun j ↦ ⟨hc 1 0 (by decide) (by decide) j, hc 1 1 (by decide) (by decide) j⟩⟩

end Reservoir

section Fill
variable {I : Type} [Fintype I] [DecidableEq I]
variable {u v : I → I → M}

def rest (u : I → I → M) := 1 - ∑ i, u i i

def blend (u v : I → I → M) (i j : I) := u i j + rest u * v i j

private lemma MU.restProj (h : MU u) : Proj (rest u) :=
  projCompl h.totalProj

omit [DecidableEq I] in
private lemma Comm.restComm {x : M} (h : Comm x u) : Commute x (rest u) :=
  (Commute.one_right x).sub_right h.sum

private lemma MU.absorb (h : MU u) (i j : I) :
    rest u * u i j = 0 ∧ u i j * rest u = 0 := by
  simp only [rest, sub_mul, mul_sub, one_mul, mul_one,
    (h.diagSum i j).1, (h.diagSum i j).2, sub_self, and_self]

omit [DecidableEq I] in
private lemma Cross.restComm (h : Cross u v) (i j : I) : Commute (rest u) (v i j) :=
  (Comm.restComm (h.symm i j)).symm

private lemma MU.blended (hu : MU u) (hv : MU v) (hc : Cross u v) : MU (blend u v) := by
  constructor
  · intro i j
    unfold blend
    rw [star_add, star_mul, hu.adj, hv.adj, hu.restProj.1, (hc.restComm j i).eq]
  · intro i j k l
    unfold blend
    rw [add_mul, mul_add, mul_add, ← mul_assoc (u i j), (hu.absorb _ _).2, zero_mul,
      (hc.restComm i j).eq, mul_assoc (v i j), (hu.absorb _ _).1, mul_zero,
      (hc.restComm i j).symm.eq,
      (hc.restComm i j).symm.mul_mul_mul_comm, hu.restProj.2, hu.mul, hv.mul]
    split <;> simp

omit [DecidableEq I] in
private lemma restBlend (u v : I → I → M) : rest (blend u v) =
    rest u - ∑ i, rest u * v i i := by
  simp only [rest, blend, Finset.sum_add_distrib, sub_add_eq_sub_sub]

private lemma blendZero (hu : MU u) (hc : Cross u v) (i j k l : I) :
    blend u v i j * u k l = u i j * u k l := by
  rw [blend, add_mul, (hc.restComm i j).eq, mul_assoc (v i j),
    (hu.absorb k l).1, mul_zero, add_zero]

private lemma blendZeroLeft (hu : MU u) (i j k l : I) :
    u i j * blend u v k l = u i j * u k l := by
  rw [blend, mul_add, ← mul_assoc, (hu.absorb i j).2, zero_mul, add_zero]

def stages (a : ℕ → I → I → M) : ℕ → I → I → M
  | 0 => fun _ _ ↦ 0
  | n+1 => blend (stages a n) (a n)

structure Filled (τ : Tr M) (P : Alg M) (S : Set M) (ρ : ℝ)
    (a : ℕ → I → I → M) : Prop where
  mu : ∀ n, MU (a n)
  mem : ∀ n i j, a n i j ∈ P
  inside : ∀ n x, x ∈ S → Comm x (a n)
  weight : ∀ n, τ (rest (a n)) = (ρ : ℂ)^n
  stable : ∀ n m, m ≤ n → ∀ i j k l, a n i j * a m k l = a m i j * a m k l
  stableLeft : ∀ n m, m ≤ n → ∀ i j k l, a m i j * a n k l = a m i j * a m k l

variable {P : Alg M} {S : Set M} {ρ : ℝ} {a : ℕ → I → I → M}

private lemma stagesStable (hv : ∀ n, MU (stages a n))
    (hc : ∀ n, Cross (stages a n) (a n)) (n m : ℕ) (hm : m ≤ n) (i j k l : I) :
    stages a n i j * stages a m k l = stages a m i j * stages a m k l := by
  induction n, hm using Nat.le_induction generalizing i j with
  | base => rfl
  | succ n h ih =>
    have hk : stages a n k k * stages a m k l = stages a m k l := by
      have h' : stages a m k l = stages a m k k * stages a m k l := by simp [(hv m).mul]
      have hh : stages a n k k * stages a m k l = stages a m k k * stages a m k l :=
        by exact ih k k
      exact hh.trans h'.symm
    rw [stages, ← hk, ← mul_assoc, blendZero (hv n) (hc n), mul_assoc, hk]
    exact ih i j

private lemma Reservoir.build {F : ℕ → Alg M} {δ : ℝ}
    (h : Reservoir τ F S δ) (hτ : TraceState τ) (hle : ∀ n, F n ≤ P)
    [Nonempty I] :
    ∃ (ρ : ℝ) (a : ℕ → I → I → M), 0 ≤ ρ ∧ ρ < 1 ∧ Filled τ P S ρ a := by
  let k := Fintype.card I
  let β := δ^k
  let ρ := 1 - k * β
  choose v hv using fun n : ℕ ↦ h.arbitrary (I := I) (n*k)
  let a := stages v
  have hm (n : ℕ) (i j : I) : a n i j ∈ F (n*k) := by
    induction n generalizing i j with
    | zero => exact zero_mem _
    | succ n ih =>
      change blend (a n) (v n) i j ∈ _
      rw [blend, Nat.succ_mul]
      apply add_mem (h.mono (Nat.le_add_right _ _) (ih i j))
      apply mul_mem _ ((hv n).mem i j)
      exact h.mono (Nat.le_add_right _ _) (sub_mem (one_mem _) (sumMem fun l ↦ ih l l))
  have hc (n : ℕ) : Cross (a n) (v n) :=
    fun i j ↦ (hv n).overA _ (hm n i j)
  have hu (n : ℕ) : MU (a n) := by
    induction n with
    | zero =>
      change MU (fun _ _ : I ↦ (0 : M))
      exact ⟨by simp, by simp⟩
    | succ n ih => exact ih.blended (hv n).mu (hc n)
  have hi (n : ℕ) (x : M) (hx : x ∈ S) : Comm x (a n) := by
    induction n with
    | zero => exact fun _ _ ↦ Commute.zero_right _
    | succ n ih =>
      exact fun i j ↦ (ih i j).add_right
        (ih.restComm.mul_right ((hv n).inside x hx i j))
  have ht (n : ℕ) : τ (rest (a n)) = (ρ : ℂ)^n := by
    induction n with
    | zero => simp [rest, a, stages, hτ.one]
    | succ n ih =>
      have hmem : rest (a n) ∈ F (n*k) :=
        sub_mem (one_mem _) (sumMem fun l ↦ hm n l l)
      change τ (rest (blend (a n) (v n))) = _
      rw [restBlend, map_sub, map_sum]
      simp only [(hv n).weight _ hmem, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ih,
        ρ, β, k, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_natCast, pow_succ]
      ring
  have hst := stagesStable (a := v) hu hc
  refine ⟨ρ, a, ?_, ?_, hu, fun n i j ↦ hle _ (hm n i j), hi, ht, hst, ?_⟩
  · have hpos := hτ.positive (rest (a 1))
    simpa [traceSq, (hu 1).restProj.1, (hu 1).restProj.2, ht] using hpos
  · have hk : 0 < k := Fintype.card_pos
    have hδ := h.pos
    exact sub_lt_self _ (by unfold β; positivity)
  · intro n m hmn i j l r
    have hh : a n r l * a m j i = a m r l * a m j i := hst n m hmn r l j i
    simpa only [star_mul, (hu n).adj, (hu m).adj] using congrArg star hh

private lemma Filled.determine (h : Filled τ P S ρ a) (hτ : TraceState τ)
    (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) {x y : M}
    (hxy : ∀ n, ∀ i : I, x * a n i i = y * a n i i) : x = y := by
  apply sub_eq_zero.mp
  apply traceSubZero hτ (fun n ↦ (h.mu n).restProj)
  · simpa only [h.weight, ← Complex.ofReal_pow, Complex.ofReal_re] using
      (show Tendsto (fun n ↦ (τ (rest (a n))).re) atTop (𝓝 0) from by
        simpa only [h.weight, ← Complex.ofReal_pow, Complex.ofReal_re] using
          tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁)
  · intro n
    rw [rest, mul_sub, mul_one, Finset.mul_sum]
    simp [sub_mul, hxy]

private lemma Filled.full (h : Filled τ P S ρ a) (hτ : TraceState τ) (hP : Factor τ P)
    (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) :
    ∃ u : I → I → M, MU u ∧ Full u ∧ (∀ i j, u i j ∈ P) ∧
      ∀ x ∈ S, Comm x u := by
  choose u hm s hs hl using fun i j ↦ hP.compact (fun n ↦ a n i j)
    (fun n ↦ h.mem n i j) (fun n ↦ normOfTriple ((h.mu n).triple i j))
  have hr (i j : I) (n : ℕ) (k l : I) : u i j * a n k l = a n i j * a n k l := by
    refine weakConst hτ (weakR (hl i j) (a n k l)) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact h.stable _ n (hm.trans ((hs i j).id_le m)) i j k l
  have hleft (i j : I) (n : ℕ) (k l : I) : a n k l * u i j = a n k l * a n i j := by
    refine weakConst hτ (weakL (hl i j) (a n k l)) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact h.stableLeft _ n (hm.trans ((hs i j).id_le m)) k l i j
  refine ⟨u, ⟨?_,?_⟩, ?_, hm, fun x hx i j ↦
    weakComm hτ (hl i j) (fun n ↦ h.inside _ x hx i j)⟩
  · intro i j
    apply h.determine hτ h₀ h₁
    intro n k
    have e := congrArg star (hleft i j n k k)
    simpa only [star_mul, (h.mu n).adj, hr] using e
  · intro i j k l
    apply h.determine hτ h₀ h₁
    intro n a'
    rw [mul_assoc, hr k, ← mul_assoc, hr i, (h.mu n).mul]
    split <;> simp [hr]
  · apply h.determine hτ h₀ h₁
    intro n k
    simp [Finset.sum_mul, hr, (h.mu n).mul]

end Fill

section Copies
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {P : Alg M} {A B : ℕ → Alg M} {e : ℕ → M} {δ : ℝ}

structure Copy (P : Alg M) (u : I → I → M) : Prop where
  mu : MU u
  full : Full u
  mem : ∀ i j, u i j ∈ P

private lemma Tower.copy (h : Tower τ A B e δ) (hτ : TraceState τ) (hP : Factor τ P)
    (hle : ∀ j, A j ≤ P) [Nonempty I] (n : ℕ) :
    ∃ u : I → I → M, Copy P u ∧ ∀ z ∈ Tests e n, Comm z u := by
  obtain ⟨ρ, a, h₀, h₁, ha⟩ := (h.reservoir hτ n).build (I := I) hτ (fun i ↦ hle _)
  obtain ⟨u, hu, hfull, hm, hc⟩ := ha.full hτ hP h₀ h₁
  exact ⟨u, ⟨hu, hfull, hm⟩, hc⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
private lemma Tower.cross (g : Tower τ A B e δ)
    {u : I → I → M} {v : J → J → M} {i j : ℕ} (hij : i ≠ j)
    (hu : ∀ z ∈ Tests e i, Comm z u) (hv : ∀ z ∈ Tests e j, Comm z v) :
    Cross u v := by
  intro a b
  apply hv
  intro l
  have h := g.tests_disjoint (Ne.symm hij) l
  exact ⟨(hu _ h.1 a b).symm, (hu _ h.2 a b).symm⟩

end Copies

section Switch

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {P : Alg M} {u w : I → I → M} {v : J → J → M}

/-- Changing one finite corner for the next one. -/
def cut (u : I → I → M) (f : J ↪ I) := ∑ b, u (f b) (f b)

/-- A partial isometry between the two J-corners in u and w. -/
def turn (u : I → I → M) (v : J → J → M) (w : I → I → M) (f : J ↪ I) :=
  ∑ b, ∑ c, ∑ a, u (f b) a * v c b * w a (f c)

/-- The transported coefficients no longer involve w. -/
def liftOld (u : I → I → M) (v : J → J → M) (f : J ↪ I) (x : M) :=
  ∑ b, ∑ a, ∑ d, u a (f b) * x * u (f d) a * v b d

private lemma turnAdj (hu : MU u) (hv : MU v) (hw : MU w) (f : J ↪ I) :
    star (turn u v w f) = turn w v u f := by
  unfold turn
  simp only [star_sum, star_mul, hu.adj, hv.adj, hw.adj, mul_assoc]
  rw [Finset.sum_comm]

private lemma reorder (A B C x D E F : M) (ab : Commute A B) (ac : Commute A C)
    (ax : Commute A x) (ad : Commute A D) (ae : Commute A E) (bc : Commute B C)
    (bx : Commute B x) (bd : Commute B D) :
    A * B * C * x * (D * E * F) = C * x * D * (B * E) * (A * F) := by
  simp only [mul_assoc]
  rw [ab.left_comm, ac.left_comm, ax.left_comm, ad.left_comm, ae.left_comm, bc.left_comm,
    bx.left_comm, bd.left_comm]

private lemma turnEval (hv : MU v) (hw : MU w)
    (cuv : Cross u v) (cuw : Cross u w) (cvw : Cross v w)
    (f : J ↪ I) (x : M) (hxv : Comm x v) (hxw : Comm x w) :
    turn w v u f * x * turn u v w f = liftOld u v f x * cut w f := by
  have he (b c : J) (a : I) (d e : J) (g : I) :
      w (f c) a * v b c * u a (f b) * x * (u (f d) g * v e d * w g (f e)) =
      if a = g then (if c = e then
        u a (f b) * x * u (f d) g * v b d * w (f c) (f e) else 0) else 0 := by
    rw [reorder _ _ _ _ _ _ _ (cvw.symm _ _ _ _) (cuw.symm _ _ _ _) (hxw _ _).symm
      (cuw.symm _ _ _ _) (cvw.symm _ _ _ _) (cuv.symm _ _ _ _) (hxv _ _).symm
      (cuv.symm _ _ _ _), hv.mul, hw.mul]
    split <;> split <;> simp_all only [mul_zero, zero_mul]
  unfold turn liftOld cut
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, he, Fintype.sum_ite_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]

private lemma turnInit (hu : Copy P u) (hv : Copy P v) (hw : Copy P w)
    (cuv : Cross u v) (cuw : Cross u w) (cvw : Cross v w) (f : J ↪ I) :
    star (turn u v w f) * turn u v w f = cut w f := by
  have huf := hu.full
  have hvf := hv.full
  unfold Full at huf hvf
  have he : liftOld u v f (1 : M) = 1 := by
    unfold liftOld
    simp only [mul_one, hu.mu.mul, EmbeddingLike.apply_eq_iff_eq,
      ite_mul, zero_mul, Fintype.sum_ite_eq, ← Finset.sum_mul, huf, one_mul, hvf]
  rw [turnAdj hu.mu hv.mu hw.mu, ← mul_one (turn w v u f),
    turnEval hv.mu hw.mu cuv cuw cvw f 1
      (fun _ _ ↦ Commute.one_left _) (fun _ _ ↦ Commute.one_left _), he, one_mul]

private lemma turnFinal (hu : Copy P u) (hv : Copy P v) (hw : Copy P w)
    (cuv : Cross u v) (cuw : Cross u w) (cvw : Cross v w) (f : J ↪ I) :
    turn u v w f * star (turn u v w f) = cut u f := by
  have h := turnInit hw hv hu cvw.symm cuw.symm cuv.symm f
  rw [turnAdj hw.mu hv.mu hu.mu] at h
  rw [turnAdj hu.mu hv.mu hw.mu]
  exact h

omit [DecidableEq I] [DecidableEq J] in
private lemma commTurn {x : M} (hx : Comm x u) (hy : Comm x v) (hz : Comm x w) (f : J ↪ I) :
    Commute x (turn u v w f) := by
  unfold turn
  exact Commute.sum_right _ _ _ fun _ _ ↦ Commute.sum_right _ _ _ fun _ _ ↦
    Commute.sum_right _ _ _ fun _ _ ↦ ((hx _ _).mul_right (hy _ _)).mul_right (hz _ _)

private lemma memTurn (hu : Copy P u) (hv : Copy P v) (hw : Copy P w) (f : J ↪ I) :
    turn u v w f ∈ P :=
  sumMem fun _ ↦ sumMem fun _ ↦ sumMem fun _ ↦
    mul_mem (mul_mem (hu.mem _ _) (hv.mem _ _)) (hw.mem _ _)

private lemma memLift (hu : Copy P u) (hv : Copy P v) (f : J ↪ I)
    {x : M} (hx : x ∈ P) : liftOld u v f x ∈ P :=
  sumMem fun _ ↦ sumMem fun _ ↦ sumMem fun _ ↦
    mul_mem (mul_mem (mul_mem (hu.mem _ _) hx) (hu.mem _ _)) (hv.mem _ _)

end Switch

section Sizes

/-- Restricting a doubled matrix algebra to M_n ⊗ 1. -/
def twice {n : ℕ} (u : Fin (n*2) → Fin (n*2) → M) (a b : Fin n) :=
  ∑ i : Fin 2, u (finProdFinEquiv (a,i)) (finProdFinEquiv (b,i))

variable {n : ℕ} {P : Alg M} {u : Fin (n*2) → Fin (n*2) → M}

private lemma Copy.twice (h : Copy P u) : Copy P (twice u) := by
  refine ⟨⟨?_,?_⟩, ?_, fun _ _ ↦ sumMem fun _ ↦ h.mem _ _⟩
  · intro a b
    simp only [Corner511.twice, star_sum, h.mu.adj]
  · intro a b c d
    simp only [Corner511.twice, Finset.sum_mul, Finset.mul_sum, h.mu.mul, Equiv.apply_eq_iff_eq,
      Prod.mk.injEq]
    by_cases hb : b = c
    · simp [hb]
    · simp [hb]
  · unfold Full Corner511.twice
    rw [← Fintype.sum_prod_type (fun p : Fin n × Fin 2 ↦
      u (finProdFinEquiv p) (finProdFinEquiv p)),
      Equiv.sum_comp finProdFinEquiv (fun a ↦ u a a)]
    exact h.full

private lemma Comm.twice {x : M} (h : Comm x u) : Comm x (twice u) :=
  fun _ _ ↦ Commute.sum_right _ _ _ fun _ _ ↦ h _ _

private lemma MU.cutProj {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J]
    {v : I → I → M} (h : MU v) (f : J ↪ I) : Proj (cut v f) :=
  (h.restrict f).totalProj

private lemma MU.cutTrace {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]
    [Nonempty I] {v : I → I → M} (h : MU v) (hτ : TraceState τ) (hv : Full v)
    (f : J ↪ I) {x : M} (hx : Comm x v) :
    τ (x * cut v f) = ((Fintype.card J : ℂ) / Fintype.card I) * τ x := by
  have hw (i : I) : τ (x * v i i) = τ x / Fintype.card I := by
    rw [eq_div_iff (by exact_mod_cast Fintype.card_pos.ne'), mul_comm]
    exact (h.trFull hv hτ hx i).symm
  simp only [cut, Finset.mul_sum, map_sum, hw, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

private lemma twiceSupport (h : MU u) {d d' : ℕ} (hd : d ≤ n) (hd' : d' ≤ n * 2)
    (hl : d' ≤ d * 2) :
    cut (twice u) (Fin.castLEEmb hd) * cut u (Fin.castLEEmb hd') =
      cut u (Fin.castLEEmb hd') := by
  let f := Fin.castLEEmb hd
  have ht (a : Fin d) (b : Fin 2) : cut (twice u) f *
      u (finProdFinEquiv (f a,b)) (finProdFinEquiv (f a,b)) =
      u (finProdFinEquiv (f a,b)) (finProdFinEquiv (f a,b)) := by
    simp only [cut, twice, Finset.sum_mul, h.mul, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq]
    simp [ite_and]
  unfold cut
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let x := Fin.castLEEmb hd' i
  have hsmall : (finProdFinEquiv.symm x).1.val < d := by
    show i.val / 2 < d
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (i.isLt.trans_le hl)
  let a : Fin d := ⟨_, hsmall⟩
  have hrep : finProdFinEquiv (f a, (finProdFinEquiv.symm x).2) = x := by
    apply (finProdFinEquiv.symm : Fin (n*2) ≃ Fin n × Fin 2).injective
    rw [Equiv.symm_apply_apply]
    exact Prod.ext (Fin.ext rfl) rfl
  simpa only [hrep] using! ht a (finProdFinEquiv.symm x).2

def num (t : ℝ) (n : ℕ) : ℕ := ⌈t * 2^n⌉₊

private lemma numPos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < num t n :=
  Nat.ceil_pos.mpr (by positivity)

private lemma numLe {t : ℝ} (ht : t ≤ 1) (n : ℕ) : num t n ≤ 2^n := by
  apply Nat.ceil_le.mpr
  push_cast
  exact mul_le_of_le_one_left (by positivity) ht

private lemma numStep (t : ℝ) (n : ℕ) : num t (n+1) ≤ num t n * 2 := by
  apply Nat.ceil_le.mpr
  push_cast
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by norm_num)

private lemma numTendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n ↦ (num t n : ℂ) / (2 : ℂ)^n) atTop (𝓝 (t : ℂ)) := by
  have hq : Tendsto (fun n ↦ ((2 : ℝ)^n)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).inv_tendsto_atTop
  have hu := tendsto_const_nhds (x := t) (f := atTop) |>.add hq
  rw [add_zero] at hu
  have hr : Tendsto (fun n ↦ (num t n : ℝ) / (2 : ℝ)^n) atTop (𝓝 t) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · intro n
      exact (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr (Nat.le_ceil _)
    · intro n
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n), add_mul, inv_mul_cancel₀ (by positivity)]
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ t * 2^n)).le
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hr

end Sizes

section Local

variable {e : ℕ → M} {n : ℕ}

/-- Operators commuting with every reserved pair starting at block n. -/
def Safe (e : ℕ → M) (n : ℕ) (x : M) := ∀ i, n ≤ i → x ∈ Tests e i

private lemma Safe.mono {x : M} (h : Safe e n x) {m : ℕ} (hle : n ≤ m) : Safe e m x :=
  fun i hi ↦ h i (hle.trans hi)

private lemma Safe.one (e : ℕ → M) (n : ℕ) : Safe e n 1 :=
  fun _ _ _ ↦ ⟨Commute.one_left _, Commute.one_left _⟩

private lemma Safe.mul {x y : M} (hx : Safe e n x) (hy : Safe e n y) : Safe e n (x*y) :=
  fun i hi j ↦ ⟨(hx i hi j).1.mul_left (hy i hi j).1, (hx i hi j).2.mul_left (hy i hi j).2⟩

private lemma Safe.star {x : M} (hx : Safe e n x) (hp : ∀ i, Proj (e i)) :
    Safe e n (star x) := by
  intro i hi j
  exact ⟨by simpa only [(hp _).1] using (hx i hi j).1.star_star,
    by simpa only [(hp _).1] using (hx i hi j).2.star_star⟩

private lemma Safe.sum {I : Type} [Fintype I] {x : I → M} (h : ∀ i, Safe e n (x i)) :
    Safe e n (∑ i, x i) := by
  intro j hj m
  exact ⟨Commute.sum_left _ _ _ fun i _ ↦ (h i j hj m).1,
    Commute.sum_left _ _ _ fun i _ ↦ (h i j hj m).2⟩

private lemma Safe.turn {I J : Type} [Fintype I] [Fintype J]
    {u w : I → I → M} {v : J → J → M} {f : J ↪ I}
    (hu : ∀ i j, Safe e n (u i j)) (hv : ∀ i j, Safe e n (v i j))
    (hw : ∀ i j, Safe e n (w i j)) : Safe e n (Corner511.turn u v w f) :=
  Safe.sum fun _ ↦ Safe.sum fun _ ↦ Safe.sum fun _ ↦
    ((hu _ _).mul (hv _ _)).mul (hw _ _)

private lemma Safe.liftOld {I J : Type} [Fintype I] [Fintype J]
    {u : I → I → M} {v : J → J → M} {f : J ↪ I} {x : M}
    (hx : Safe e n x) (hu : ∀ i j, Safe e n (u i j))
    (hv : ∀ i j, Safe e n (v i j)) : Safe e n (Corner511.liftOld u v f x) :=
  Safe.sum fun _ ↦ Safe.sum fun _ ↦ Safe.sum fun _ ↦
    (((hu _ _).mul hx).mul (hu _ _)).mul (hv _ _)

private lemma Tower.safe {A B : ℕ → Alg M} {δ : ℝ}
    {I : Type} {u : I → I → M} (g : Tower τ A B e δ) (m : ℕ)
    (h : ∀ z ∈ Tests e m, Comm z u) (hm : m < n) (i j : I) : Safe e n (u i j) := by
  intro k hk l
  have h' := g.tests_disjoint (show k ≠ m by omega) l
  exact ⟨(h _ h'.1 i j).symm, (h _ h'.2 i j).symm⟩

private lemma supportR (hτ : TraceState τ) {v p : M} (hv : star v * v = p) (hp : Proj p) :
    v * p = v := by
  apply sub_eq_zero.mp
  apply hτ.faithful
  simp only [traceSq, star_sub, star_mul, hp.1, sub_mul, mul_sub]
  simp only [mul_assoc p (star v), ← mul_assoc (star v) v, hv, hp.2,
    sub_self, map_zero, Complex.zero_re]

private lemma supportL (hτ : TraceState τ) {v p : M} (hv : v * star v = p) (hp : Proj p) :
    p * v = v := by
  have h' := supportR hτ (show star (star v) * star v = p by simpa) hp
  simpa [hp.1] using congrArg star h'

end Local

/-- The finite-stage data used in the successive corner identifications. -/
structure Links (τ : Tr M) (P : Alg M) (C : ℕ → Alg M) (e : ℕ → M)
    (t : ℝ) (v q r : ℕ → M) : Prop where
  stages : ∀ n x, x ∈ C n → Safe e n x
  proj : ∀ i, Proj (e i)
  mem : ∀ i, v i ∈ P
  level : ∀ i, Safe e (2*i+3) (v i)
  early : ∀ i x, Safe e (2*i) x → Commute x (v i)
  final : ∀ i, v i * star (v i) = q i
  initial : ∀ i, star (v i) * v i = r i
  qproj : ∀ i, Proj (q i)
  rproj : ∀ i, Proj (r i)
  nest : ∀ i, r i * q (i+1) = q (i+1)
  tr : ∀ i x, Safe e (2*i) x →
    τ (x * q i) = ((num t i : ℂ) / 2^i) * τ x
  move : ∀ i x, Safe e (2*i+1) x →
    ∃ y, Safe e (2*i+2) y ∧ (x ∈ P → y ∈ P) ∧ star (v i) * x * v i = y * r i

section BuildLinks

private lemma Tower.links {P : Alg M} {A B : ℕ → Alg M} {e : ℕ → M} {δ t : ℝ}
    (g : Tower τ A B e δ) (hτ : TraceState τ) (hP : Factor τ P)
    (hle : ∀ j, A j ≤ P) (ht : 0 < t) (ht₁ : t ≤ 1) :
    ∃ v q r, Links τ P B e t v q r := by
  have hnonempty (n : ℕ) : Nonempty (Fin (num t n)) := ⟨⟨0,numPos ht n⟩⟩
  choose U hU hUi using fun n : ℕ ↦ g.copy (I := Fin (2^n)) hτ hP hle (2*n)
  choose V hV hVi using fun n : ℕ ↦ g.copy (I := Fin (num t n)) hτ hP hle (2*n+1)
  let W (n : ℕ) : Fin (2^n) → Fin (2^n) → M := twice (U (n+1))
  have hW (n : ℕ) : Copy P (W n) := (hU (n+1)).twice
  let f (n : ℕ) := Fin.castLEEmb (numLe ht₁ n)
  have hUV (n : ℕ) : Cross (U n) (V n) :=
    g.cross (show 2*n ≠ 2*n+1 by omega) (hUi n) (hVi n)
  have hUW (n : ℕ) : Cross (U n) (W n) := fun i j ↦
    (g.cross (show 2*n ≠ 2*(n+1) by omega) (hUi n) (hUi (n+1)) i j).twice
  have hVW (n : ℕ) : Cross (V n) (W n) := fun i j ↦
    (g.cross (show 2*n+1 ≠ 2*(n+1) by omega) (hVi n) (hUi (n+1)) i j).twice
  refine ⟨fun n ↦ turn (U n) (V n) (W n) (f n), fun n ↦ cut (U n) (f n),
    fun n ↦ cut (W n) (f n), ?_⟩
  constructor
  · exact fun n x hx _ hi ↦ g.tests_early hx hi
  · exact fun i ↦ (g.hi i).proj
  · exact fun i ↦ memTurn (hU i) (hV i) (hW i) _
  · intro n
    exact Safe.turn (g.safe _ (hUi n) (by omega)) (g.safe _ (hVi n) (by omega))
      (fun i j ↦ Safe.sum fun k ↦ g.safe _ (hUi (n+1)) (by omega) _ _)
  · intro i x hx
    exact commTurn (hUi i _ (hx _ le_rfl)) (hVi i _ (hx _ (by omega)))
      (hUi (i+1) _ (hx _ (by omega))).twice _
  · exact fun i ↦ turnFinal (hU i) (hV i) (hW i) (hUV i) (hUW i) (hVW i) _
  · exact fun i ↦ turnInit (hU i) (hV i) (hW i) (hUV i) (hUW i) (hVW i) _
  · exact fun i ↦ (hU i).mu.cutProj _
  · exact fun i ↦ (hW i).mu.cutProj _
  · exact fun i ↦ twiceSupport (hU (i+1)).mu _ _ (numStep t i)
  · intro i x hx
    simpa using (hU i).mu.cutTrace hτ (hU i).full (f i) (hUi i x (hx _ le_rfl))
  · intro i x hx
    refine ⟨liftOld (U i) (V i) (f i) x, ?_, fun hp ↦ memLift (hU i) (hV i) _ hp, ?_⟩
    · exact Safe.liftOld (hx.mono (by omega)) (g.safe _ (hUi i) (by omega))
        (g.safe _ (hVi i) (by omega))
    · rw [turnAdj (hU i).mu (hV i).mu (hW i).mu]
      exact turnEval (hV i).mu (hW i).mu (hUV i) (hUW i) (hVW i) _
        x (hVi i x (hx _ le_rfl)) (hUi (i+1) x (hx _ (by omega))).twice

end BuildLinks

/-- Product of the first n partial isometries and the decreasing sequence of final supports. -/
def prod (v : ℕ → M) : ℕ → M
  | 0 => 1
  | n+1 => prod v n * v n

def target (v : ℕ → M) (n : ℕ) := prod v (n+1) * star (prod v (n+1))

def tail (v : ℕ → M) (j n : ℕ) := star (prod v j) * prod v (n+1)

variable {P : Alg M} {C : ℕ → Alg M} {e v q r : ℕ → M} {t : ℝ}

private lemma prod_step (v : ℕ → M) (j : ℕ) : prod v (j+1) = prod v j * v j := rfl

private lemma target_def (v : ℕ → M) (j : ℕ) : target v j = prod v (j+1) * star (prod v (j+1)) := rfl

namespace Links
variable (g : Links τ P C e t v q r)
include g

private lemma qr (hτ : TraceState τ) (n : ℕ) : q n * v n = v n :=
  supportL hτ (g.final n) (g.qproj n)

private lemma vr (hτ : TraceState τ) (n : ℕ) : v n * r n = v n :=
  supportR hτ (g.initial n) (g.rproj n)

private lemma rv (hτ : TraceState τ) (n : ℕ) : r n * v (n+1) = v (n+1) := by
  calc
    _ = r n * (q (n+1) * v (n+1)) := by rw [g.qr hτ]
    _ = v (n+1) := by rw [← mul_assoc, g.nest, g.qr hτ]

private lemma prod_mem (n : ℕ) : prod v n ∈ P := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem ih (g.mem n)

private lemma prod_safe (n : ℕ) : Safe e (2*n + 1) (prod v n) := by
  induction n with
  | zero => exact Safe.one _ _
  | succ n ih =>
    exact (ih.mono (by omega : 2*n+1 ≤ 2*(n+1)+1)).mul (g.level n)

private lemma prod_init (hτ : TraceState τ) (n : ℕ) :
    star (prod v (n+1)) * prod v (n+1) = r n := by
  induction n with
  | zero => simpa [prod] using g.initial 0
  | succ n ih =>
    rw [prod_step v (n+1), star_mul, mul_assoc, ← mul_assoc (star (prod _ _)), ih,
      g.rv hτ, g.initial]

private lemma prod_triple (hτ : TraceState τ) (n : ℕ) :
    prod v (n+1) * star (prod v (n+1)) * prod v (n+1) = prod v (n+1) :=
  by rw [mul_assoc, g.prod_init hτ n,
    supportR hτ (g.prod_init hτ n) (g.rproj n)]

private lemma tgt_proj (hτ : TraceState τ) (n : ℕ) : Proj (target v n) := by
  unfold target
  constructor
  · rw [star_mul, star_star]
  · rw [← mul_assoc, g.prod_triple hτ]

private lemma tgt_le (hτ : TraceState τ) {i j : ℕ} (h : i ≤ j) :
    target v i * target v j = target v j := by
  have help : target v i * prod v (j+1) = prod v (j+1) := by
    induction j, h using Nat.le_induction with
    | base => exact g.prod_triple hτ i
    | succ j _ ih => rw [prod_step v (j+1), ← mul_assoc, ih]
  rw [target_def v j, ← mul_assoc, help]

private lemma tail_init (hτ : TraceState τ) (i : ℕ) : tail v i i = v i := by
  cases i with
  | zero => simp [tail, prod]
  | succ n => rw [tail, prod_step v (n+1), ← mul_assoc, g.prod_init hτ, g.rv hτ]

private lemma tail_next (hτ : TraceState τ) {i j : ℕ} (h : i ≤ j) :
    star (tail v i j) * tail v i j = r j := by
  induction j, h using Nat.le_induction with
  | base => rw [g.tail_init hτ, g.initial]
  | succ j _ ih =>
    have he : tail v i (j+1) = tail v i j * v (j+1) := by
      rw [tail, tail, prod_step v (j+1), mul_assoc]
    rw [he, star_mul, mul_assoc, ← mul_assoc (star (tail _ _ _)), ih, g.rv hτ, g.initial]

private lemma late_comm (hτ : TraceState τ) {i j : ℕ} (h : i ≤ j) {x : M}
    (hx : Safe e (2*i) x) : Commute x (tail v i j) := by
  induction j, h using Nat.le_induction with
  | base => rw [g.tail_init hτ]; exact g.early _ x hx
  | succ j hj ih =>
    have he : tail v i (j+1) = tail v i j * v (j+1) := by
      rw [tail, tail, prod_step v (j+1), mul_assoc]
    rw [he]
    exact ih.mul_right (g.early _ x (hx.mono (by omega)))

private lemma late_square (hτ : TraceState τ) {i j : ℕ} (h : i ≤ j) {x : M}
    (hx : Safe e (2*i) x) :
    Commute x (star (prod v i) * target v j * prod v i) := by
  have hadj : Commute x (star (tail v i j)) := by
    simpa only [star_star] using (g.late_comm hτ h (hx.star g.proj)).star_star
  simpa only [target, tail, star_mul, star_star, mul_assoc] using (g.late_comm hτ h hx).mul_right hadj

private lemma late_trace (hτ : TraceState τ) {i j : ℕ} (h : i ≤ j) {x : M}
    (hx : Safe e (2*i) x) :
    τ (x * (star (prod v i) * target v j * prod v i)) =
      ((num t j : ℂ) / 2^j) * τ x := by
  have hT : star (prod v i) * target v j * prod v i = tail v i j * star (tail v i j) := by
    simp only [target, tail, star_mul, star_star, mul_assoc]
  have hxj := hx.mono (by omega : 2*i ≤ 2*j)
  rw [hT, ← mul_assoc, (g.late_comm hτ h hx).eq, mul_assoc, hτ.cyclic (tail v i j),
    mul_assoc, g.tail_next hτ h, ← g.initial, ← mul_assoc, hτ.cyclic _ (v j),
    ← mul_assoc, ← (g.early j x hxj).eq, mul_assoc, g.final, g.tr j _ hxj]

private lemma tgt_trace (hτ : TraceState τ) (n : ℕ) :
    τ (target v n) = (num t n : ℂ) / 2^n := by
  simpa only [prod, one_mul, star_one, mul_one, hτ.one] using
    g.late_trace hτ (Nat.zero_le n) (Safe.one _ _)

end Links

def transport (u : M) (v : ℕ → M) (i : ℕ) := u * prod v i
def inside (u : M) (v : ℕ → M) (i : ℕ) (x : M) := transport u v i * x * star (transport u v i)

/-- The comparison partial isometry and the finite initial supports it transports. -/
structure Carrier (τ : Tr M) (P : Alg M) (p u : M) (e v : ℕ → M) : Prop where
  mem : u ∈ P
  onto : u * star u = p
  fixes : ∀ n, u * target v n = u
  central : ∀ i x, Safe e (2*i) x →
    Commute x (star (transport u v i) * transport u v i)
  tr : ∀ i x, Safe e (2*i) x →
    τ (x * (star (transport u v i) * transport u v i)) = τ p * τ x

private lemma Links.carrier (g : Links τ P C e t v q r) (hτ : TraceState τ)
    (hP : Factor τ P) (ht : 0 < t) (p : M) (hp : p ∈ P) (hproj : Proj p)
    (htr : τ p = (t : ℂ)) : ∃ u, Carrier τ P p u e v := by
  have hm (n : ℕ) : target v n ∈ P :=
    mul_mem (g.prod_mem _) (star_mem (g.prod_mem _))
  have hb (n : ℕ) : ‖target v n‖ ≤ 1 := normOfTriple (projTriple (g.tgt_proj hτ n))
  obtain ⟨a, ha, s, hs, hw⟩ := hP.compact (target v) hm hb
  have hal (i : ℕ) : target v i * a = a := by
    apply weakEq hτ (weakL hw _) hw
    filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
    exact g.tgt_le hτ hn
  have haProj : Proj a := by
    refine ⟨weakEq hτ (weakStar hτ hw) hw (Eventually.of_forall fun n ↦ ?_),
      weakConst hτ (weakR hw _) (Eventually.of_forall fun n ↦ hal _)⟩
    exact (g.tgt_proj hτ _).1
  have haTr : τ a = τ p := by
    rw [htr]
    refine tendsto_nhds_unique (weakTrace hw) ?_
    exact ((numTendsto ht).comp hs.tendsto_atTop).congr'
      (Eventually.of_forall fun n ↦ (g.tgt_trace hτ (s n)).symm)
  obtain ⟨u, hu, hinit, hfin⟩ := hP.comparison _ ha _ hp haProj hproj haTr
  have hw' (i : ℕ) : Weak τ (fun n ↦ star (prod v i) * target v (s n) * prod v i)
      (star (transport u v i) * transport u v i) := by
    have h : star (transport u v i) * transport u v i = star (prod v i) * a * prod v i := by
      rw [transport, star_mul, mul_assoc, ← mul_assoc (star u), hinit, mul_assoc]
    rw [h]
    exact weakR (weakL hw _) _
  refine ⟨u, hu, hfin, ?_, ?_, ?_⟩
  · intro i
    have he : a * target v i = a := by
      simpa only [star_mul, haProj.1, (g.tgt_proj hτ i).1] using congrArg star (hal i)
    calc
      _ = u * a * target v i := by rw [supportR hτ hinit haProj]
      _ = u := by rw [mul_assoc, he, supportR hτ hinit haProj]
  · intro i x hx
    apply weakEq hτ (weakL (hw' i) x) (weakR (hw' i) x)
    filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
    exact g.late_square hτ hn hx
  · intro i x hx
    rw [htr]
    refine tendsto_nhds_unique (weakTrace (weakL (hw' i) x)) ?_
    apply (((numTendsto ht).comp hs.tendsto_atTop).mul_const (τ x)).congr'
    filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
    exact (g.late_trace hτ hn hx).symm

namespace Carrier

variable {p u : M} (c : Carrier τ P p u e v)
include c

omit c in
private lemma step (i : ℕ) : transport u v (i+1) = transport u v i * v i := by
  rw [transport, transport, prod_step, mul_assoc]

private lemma full (i : ℕ) : transport u v i * star (transport u v i) = p := by
  cases i with
  | zero => simpa [transport, prod] using c.onto
  | succ i =>
    rw [transport, star_mul, ← mul_assoc, mul_assoc u,
      ← target_def, c.fixes, c.onto]

private lemma triple (hτ : TraceState τ) (hp : Proj p) (i : ℕ) :
    transport u v i * star (transport u v i) * transport u v i = transport u v i :=
  by rw [c.full, supportL hτ (c.full i) hp]

private lemma scale (hτ : TraceState τ) (i : ℕ) (x : M) (hx : Safe e (2*i) x) :
    τ (inside u v i x) = τ p * τ x := by
  rw [inside, mul_assoc, hτ.cyclic, mul_assoc, c.tr i x hx]

private lemma product (hτ : TraceState τ) (hp : Proj p) (i : ℕ) (x y : M)
    (hx : Safe e (2*i) x) :
    inside u v i (x*y) = inside u v i x * inside u v i y := by
  symm
  unfold inside
  rw [← mul_assoc, ← mul_assoc, mul_assoc (_ * x), mul_assoc _ x,
    (c.central i x hx).eq, ← mul_assoc, ← mul_assoc, c.triple hτ hp,
    mul_assoc _ x]

private lemma persists (hτ : TraceState τ) (g : Links τ P C e t v q r) (i : ℕ) (x : M)
    (hx : Safe e (2*i) x) :
    inside u v (i+1) x = inside u v i x := by
  have hv : transport u v i * q i = transport u v i := by
    have ht := c.fixes i
    have he : target v i * prod v i = prod v i * q i := by
      have hadj : star (prod v (i+1)) * prod v i = star (v i) := by
        simpa only [tail, star_mul, star_star] using congrArg star (g.tail_init hτ i)
      rw [target_def, mul_assoc, hadj, prod_step, mul_assoc, g.final]
    unfold transport
    rw [mul_assoc, ← he, ← mul_assoc, ht]
  have hc : Commute x (q i) := by
    rw [← g.final]
    exact (g.early i _ hx).mul_right
      (by simpa only [star_star] using (g.early i _ (hx.star g.proj)).star_star)
  rw [inside, inside, step, star_mul, mul_assoc _ (v i), ← (g.early i _ hx).eq,
    ← mul_assoc, ← mul_assoc, mul_assoc (_ * x), g.final,
    mul_assoc _ x, hc.eq, ← mul_assoc, hv]

end Carrier

open Classical in
def forward (u : M) (v e : ℕ → M) (x : M) : M :=
  if h : ∃ n, Safe e (2*n) x then inside u v h.choose x else 0

namespace Carrier

variable {p u : M} (c : Carrier τ P p u e v)
include c

private lemma stabilize (hτ : TraceState τ) (g : Links τ P C e t v q r)
    {i j : ℕ} (h : i ≤ j) {x : M} (hx : Safe e (2*i) x) :
    inside u v j x = inside u v i x := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [c.persists hτ g j x (hx.mono (by omega)), ih]

private lemma value (hτ : TraceState τ) (g : Links τ P C e t v q r)
    {i : ℕ} {x : M} (hx : Safe e (2*i) x) :
    forward u v e x = inside u v i x := by
  have he : ∃ n, Safe e (2*n) x := ⟨i,hx⟩
  rw [forward, dif_pos he]
  rcases le_total i he.choose with h|h
  · exact c.stabilize hτ g h hx
  · exact (c.stabilize hτ g h he.choose_spec).symm

private lemma valueStage (hτ : TraceState τ) (g : Links τ P C e t v q r)
    {i : ℕ} {x : M} (hx : x ∈ C i) :
    forward u v e x = inside u v i x :=
  c.value hτ g ((g.stages i x hx).mono (by omega : i ≤ 2*i))

/-- The compressed image of any one finite stage has an exact preimage commuting
with a suitable tail. This works simultaneously for the two rows. -/
private lemma inverse (hτ : TraceState τ) (g : Links τ P C e t v q r)
    (i : ℕ) (y : M) (hy : y ∈ C i) :
    ∃ z, Safe e (2*(i+1)) z ∧ (y ∈ P → z ∈ P) ∧ forward u v e z = u * y * star u := by
  let x := star (prod v i) * y * prod v i
  have hx : Safe e (2*i+1) x :=
    (((g.prod_safe i).star g.proj).mul ((g.stages i y hy).mono (by omega))).mul (g.prod_safe i)
  obtain ⟨z, hz, hzP, hEq⟩ := g.move i x hx
  refine ⟨z, hz, fun hyp ↦ hzP (mul_mem (mul_mem (star_mem (g.prod_mem _)) hyp)
    (g.prod_mem _)), ?_⟩
  have hback : star (prod v (i+1)) * y * prod v (i+1) = z * r i := by
    simpa only [x, prod_step v i, star_mul, mul_assoc] using hEq
  have hright : r i * star (prod v (i+1)) = star (prod v (i+1)) := by
    simpa only [star_mul, (g.rproj i).1] using
      congrArg star (supportR hτ (g.prod_init hτ i) (g.rproj i))
  have hadj : target v i * star u = star u := by
    simpa only [star_mul, (g.tgt_proj hτ i).1] using congrArg star (c.fixes i)
  rw [c.value hτ g (show Safe e (2*(i+1)) z from hz), inside, transport, star_mul]
  calc
    _ = u * prod v (i+1) * (z * r i) * (star (prod v (i+1)) * star u) := by
      simp only [mul_assoc, ← mul_assoc (r i) (star (prod v (i+1))), hright]
    _ = u * target v i * y * (target v i * star u) := by
      rw [← hback]
      simp only [target, mul_assoc]
    _ = _ := by rw [c.fixes, hadj]

private lemma contractive (hτ : TraceState τ) (hp : Proj p) (g : Links τ P C e t v q r)
    {i j : ℕ} {x y : M} (hx : Safe e (2*i) x) (hy : y ∈ C j) :
    traceSq τ (forward u v e x - forward u v e y) ≤ traceSq τ (x-y) := by
  have hi : 2*i ≤ 2*(i+j) := by omega
  have hj : j ≤ 2*(i+j) := by omega
  rw [c.value hτ g (hx.mono hi), c.value hτ g ((g.stages _ y hy).mono hj)]
  simpa only [inside, mul_sub, sub_mul] using sqSqueeze hτ (c.triple hτ hp (i+j)) (x-y)

private lemma dense (hτ : TraceState τ) (hp : Proj p) (g : Links τ P C e t v q r)
    {Q : Alg M} {A : ℕ → Alg M} (h : RowLimit τ A Q)
    (hin : ∀ i, A i ≤ C i) (hcase : Q = P ∨ Q = ⊤)
    (x : M) (hx : x ∈ Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ j, ∃ a ∈ A j, traceSq τ (p*x*p - forward u v e a) < ε := by
  have hu : u ∈ Q := by
    rcases hcase with he|he
    · rw [he]; exact c.mem
    · rw [he]; trivial
  have he : 0 < ε / 4 := by positivity
  obtain ⟨i,y,hy,hys⟩ := h.2 _ (mul_mem (mul_mem (star_mem hu) hx) hu) _ he
  obtain ⟨z,hz,hzp,hzy⟩ := c.inverse hτ g i y (hin _ hy)
  have hq : z ∈ Q := by
    rcases hcase with rfl|rfl
    · exact hzp (h.1 _ hy)
    · trivial
  obtain ⟨j,a,ha,has⟩ := h.2 z hq _ he
  refine ⟨j,a,ha,?_⟩
  have huTriple : u * star u * u = u := by rw [c.onto, supportL hτ c.onto hp]
  have hfirst : traceSq τ (p*x*p - forward u v e z) < ε / 4 := by
    rw [hzy]
    have heq : p*x*p - u*y*star u = u * (star u*x*u - y) * star u := by
      rw [← c.onto]
      simp only [mul_sub, sub_mul, mul_assoc]
    rw [heq]
    exact (sqSqueeze hτ huTriple _).trans_lt hys
  have hsecond := (c.contractive hτ hp g hz (hin _ ha)).trans_lt has
  have hs := sqBoundAdd hτ (p*x*p - forward u v e z) (forward u v e z - forward u v e a)
  rw [sub_add_sub_cancel] at hs
  linarith

end Carrier

/-- In fact, every nonzero corner of such a pair works. -/
private lemma compressed {B : ℕ → Alg M} (grid : Grid τ B C) (hτ : TraceState τ)
    (hP : Factor τ P) (hB : RowLimit τ B P) (hC : RowLimit τ C ⊤)
    (p : M) (hp : p ∈ P) (hproj : Proj p) (htr : τ p = (t : ℂ))
    (ht : 0 < t) : Realized τ P p := by
  have ht₁ : t ≤ 1 := by
    have hpos := hτ.positive (1-p)
    simpa only [traceSq, (projCompl hproj).1, (projCompl hproj).2, map_sub,
      hτ.one, htr, Complex.sub_re, Complex.one_re, Complex.ofReal_re, sub_nonneg] using hpos
  obtain ⟨δ, e, hδ, hδ₁, hstep, hJones⟩ := grid.horizontal
  have hBC : ∀ i, B i ≤ C i := fun i ↦ (grid.square i).ac
  have tower : Tower τ B C e δ := ⟨hδ,hδ₁,hBC,fun i ↦ (hstep i).1,
    fun i ↦ (hstep i).2,hJones⟩
  obtain ⟨v,q,r,g⟩ := tower.links hτ hP hB.1 ht ht₁
  obtain ⟨u,c⟩ := g.carrier hτ hP ht p hp hproj htr
  refine ⟨M, inferInstance, τ, B, C, forward u v e, hτ, grid, ?_, ?_, ?_,
    c.dense hτ hproj g hB hBC (Or.inl rfl),
    fun x ↦ c.dense hτ hproj g hC (fun _ ↦ le_rfl) (Or.inr rfl) x (by trivial)⟩
  · rw [c.valueStage hτ g (one_mem (C 0)), inside, mul_one, c.full]
  · intro i x hx
    have hs : Safe e (2*i) x := (g.stages i x hx).mono (by omega)
    have hl : p * transport u v i = transport u v i := supportL hτ (c.full _) hproj
    have hr : star (transport u v i) * p = star (transport u v i) := by
      simpa only [star_mul, hproj.1] using congrArg star hl
    rw [c.valueStage hτ g hx]
    refine ⟨?_, ?_, c.scale hτ i x hs, ?_, ?_, ?_⟩
    · rw [inside, ← mul_assoc, ← mul_assoc, hl]
    · rw [inside, mul_assoc, hr]
    · rw [c.valueStage hτ g (star_mem hx)]
      simp only [inside, star_mul, star_star, mul_assoc]
    · intro a
      rw [c.valueStage hτ g ((C i).smul_mem hx a)]
      simp only [inside, mul_smul_comm, smul_mul_assoc]
    · intro y hy
      rw [c.valueStage hτ g hy, c.valueStage hτ g (add_mem hx hy),
        c.valueStage hτ g (mul_mem hx hy)]
      exact ⟨by simp only [inside, mul_add, add_mul], c.product hτ hproj i x y hs⟩
  · intro i x hx
    rw [c.valueStage hτ g (hBC i hx)]
    have hu : transport u v i ∈ P := mul_mem c.mem (g.prod_mem _)
    exact mul_mem (mul_mem hu (hB.1 _ hx)) (star_mem hu)

end Corner511

theorem OMA.solution : type_of% @OMA.S_mo_511823.main := by
  intro M inst τ N P A B C e t hτ _ hP _ _ grid _ hB hC ht _ p hp hproj htr
  exact Corner511.compressed grid hτ hP hB hC p hp hproj htr ht
