import OMAStatements.S_mo_179803

open OMA.S_mo_179803 MeasureTheory Filter Set
open scoped BigOperators ENNReal

namespace OMA.P_mo_179803

private def offset (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => offset g k + g k

private lemma offset_congr {g h : ℕ → ℕ} {n : ℕ} (he : ∀ k < n, g k = h k) :
    offset g n = offset h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [offset, offset, ih (fun k hk => he k (by omega)), he n (by omega)]

/-- Between marked vertices, each path has a unique continuation. A repeat
among boundedly many visits to these vertices has one of finitely many lags. -/
private lemma gap_bound {Y V E : Type} [Fintype V] [Fintype E]
    (v : Y → ℕ → V) (e : Y → ℕ → E) (src dst : E → V)
    (hs : ∀ x t, src (e x t) = v x t) (hd : ∀ x t, dst (e x t) = v x (t+1))
    (mark : V → Prop) [DecidablePred mark]
    (hdet : ∀ a b, src a = src b → ¬ mark (src a) → dst a = dst b)
    (hrec : ∀ x t, ∃ k : ℕ, mark (v x (t+k)))
    {K : ℕ} (hK : Fintype.card {w // mark w} ≤ K) :
    ∃ D : Finset ℕ,
      D.card ≤ (Fintype.card {b // mark (src b)}) ^ K * (K+1) * (K+1) ∧
      ∀ x, ∃ s d : ℕ, s ≤ (K+1) * Fintype.card V ∧
        0 < d ∧ d ∈ D ∧ v x s = v x (s+d) := by
  classical
  let delay x t := Nat.find (hrec x t)
  have hit x t : mark (v x (t + delay x t)) := Nat.find_spec (hrec x t)
  have miss x t {k : ℕ} (hk : k < delay x t) : ¬ mark (v x (t+k)) :=
    fun hm => (Nat.not_lt_of_ge (Nat.find_min' (hrec x t) hm)) hk
  have sync {x y : Y} {s t : ℕ} (h : v x s = v y t) :
      ∀ k, k ≤ delay x s → k ≤ delay y t → v x (s+k) = v y (t+k) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
        intro hx hy
        have he := ih (by omega) (by omega)
        have hsrc : src (e x (s+k)) = src (e y (t+k)) := by simpa only [hs] using he
        have hs' : ¬ mark (src (e x (s+k))) := by
          rw [hs]
          exact miss x s (by omega)
        simpa only [hd, Nat.add_assoc] using hdet _ _ hsrc hs'
  have delay_eq {x y : Y} {s t : ℕ} (h : v x s = v y t) : delay x s = delay y t := by
    rcases lt_trichotomy (delay x s) (delay y t) with hlt | he | hgt
    · exact (miss y t hlt (sync h _ le_rfl hlt.le ▸ hit x s)).elim
    · exact he
    · exact (miss x s hgt ((sync h _ hgt.le le_rfl).symm ▸ hit y t)).elim
  have delay_rem x t i (hi : i ≤ delay x t) : delay x (t+i) = delay x t - i := by
    apply le_antisymm
    · apply Nat.find_min'
      simpa only [Nat.add_assoc, Nat.add_sub_of_le hi] using hit x t
    · by_contra! h
      apply miss x t (k := i + delay x (t+i)) (by omega)
      simpa only [Nat.add_assoc] using hit x (t+i)
  have delay_bound x t : delay x t + 1 ≤ Fintype.card V := by
    rw [← Fintype.card_fin (delay x t + 1)]
    apply Fintype.card_le_of_injective (fun i : Fin (delay x t + 1) => v x (t+i.val))
    intro i j hij
    have h := delay_eq hij
    rw [delay_rem x t i (by omega), delay_rem x t j (by omega)] at h
    exact Fin.ext (by omega)
  let gap (b : E) : ℕ :=
    if h : ∃ p : Y × ℕ, e p.1 p.2 = b then
      1 + delay h.choose.1 (h.choose.2+1)
    else 0
  have gap_eq x t : gap (e x t) = 1 + delay x (t+1) := by
    unfold gap
    split
    next h =>
      congr 1
      apply delay_eq
      rw [← hd, ← hd, h.choose_spec]
    next h => exact (h ⟨(x,t),rfl⟩).elim
  let next (x : Y) (t : ℕ) : ℕ := t + (1 + delay x (t+1))
  let visits (x : Y) : ℕ → ℕ := fun k => (next x)^[k] (delay x 0)
  have vzero x : visits x 0 = delay x 0 := rfl
  have vstep x k : visits x (k+1) = visits x k + (1 + delay x (visits x k + 1)) := by
    simp only [visits, Function.iterate_succ_apply', next]
  have marked x k : mark (v x (visits x k)) := by
    cases k with
    | zero => simpa only [vzero, zero_add] using hit x 0
    | succ k =>
        rw [vstep, ← Nat.add_assoc]
        exact hit x (visits x k + 1)
  have vbound x k : visits x k ≤ (k+1) * Fintype.card V := by
    induction k with
    | zero => simpa only [vzero, zero_add, one_mul] using (delay_bound x 0).trans' (Nat.le_succ _)
    | succ k ih =>
        rw [vstep, Nat.add_mul, one_mul]
        have hh := delay_bound x (visits x k + 1)
        omega
  have vinc x : StrictMono (visits x) :=
    strictMono_nat_of_lt_succ fun k => by rw [vstep]; omega
  let markedEdge (x : Y) (i : ℕ) : {b // mark (src b)} :=
    ⟨e x (visits x i), by rw [hs]; exact marked x i⟩
  let readGap (code : Fin K → {b // mark (src b)}) (i : ℕ) :=
    if hi : i < K then gap (code ⟨i,hi⟩).val else 0
  let codeLag (p : (Fin K → {b // mark (src b)}) × Fin (K+1) × Fin (K+1)) :=
    offset (readGap p.1) p.2.2.val - offset (readGap p.1) p.2.1.val
  let D := Finset.univ.image codeLag
  refine ⟨D, ?_, ?_⟩
  · exact (Finset.card_image_le).trans (by simp [Fintype.card_prod, Nat.mul_assoc])
  · intro x
    let hitVertex (i : Fin (K+1)) : {w // mark w} := ⟨v x (visits x i.val), marked x i.val⟩
    have hn := Fintype.not_injective_of_card_lt hitVertex (by simpa using Nat.lt_succ_of_le hK)
    obtain ⟨i,j,hlt,he⟩ : ∃ i j : Fin (K+1), i < j ∧ hitVertex i = hitVertex j := by
      obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hn
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i,j,h,he⟩
      · exact ⟨j,i,h,he.symm⟩
    let code (k : Fin K) := markedEdge x k
    have hv k : visits x k = delay x 0 + offset (fun t => gap (markedEdge x t).val) k := by
      induction k with
      | zero => simp only [vzero, offset, Nat.add_zero]
      | succ k ih =>
          rw [vstep, offset]
          dsimp [markedEdge]
          rw [gap_eq]
          simp only [markedEdge] at ih
          omega
    have hc (k : Fin (K+1)) : visits x k.val = delay x 0 + offset (readGap code) k.val := by
      rw [hv, offset_congr (h := readGap code)]
      intro l hl
      have hLK : l < K := by omega
      simp [readGap, hLK, code]
    have dpos : 0 < visits x j.val - visits x i.val := Nat.sub_pos_of_lt (vinc x hlt)
    have dmem : visits x j.val - visits x i.val ∈ D := by
      apply Finset.mem_image.mpr
      exact ⟨(code,i,j), Finset.mem_univ _, by
        dsimp [codeLag]
        rw [hc i, hc j, Nat.add_sub_add_left]⟩
    refine ⟨visits x i.val, visits x j.val - visits x i.val, ?_, dpos, dmem, ?_⟩
    · exact (vbound x i.val).trans (Nat.mul_le_mul_right _ (by omega))
    · rw [Nat.add_sub_of_le (vinc x hlt).le]
      exact congrArg Subtype.val he

open scoped Topology

section Blocks

variable {a : ℕ} {X : Set (Sequence a)}
variable (hX : ∀ k x, x ∈ X → S_mo_179803.translate k x ∈ X)

private lemma block_shift (n : ℕ) (x : X) (k t : ℤ) :
    block n (shift hX k x).val t = block n x.val (k+t) := by
  ext i
  simp only [block, shift, S_mo_179803.translate, Int.add_assoc]

private lemma mem_language {n : ℕ} {w : Fin n → Fin a} :
    w ∈ language X n ↔ ∃ x : X, block n x.val 0 = w := by
  classical
  simp [language]

private def vertex (n : ℕ) (x : X) (t : ℤ) : ↥(language X n) :=
  ⟨block n x.val t, mem_language.mpr ⟨shift hX t x, by rw [block_shift, add_zero]⟩⟩

private lemma coe_vertex {n : ℕ} (w : ↥(language X n)) :
    ∃ x : X, vertex hX n x 0 = w := by
  obtain ⟨x,hx⟩ := mem_language.mp w.property
  exact ⟨x, Subtype.ext hx⟩

private def src {n : ℕ} (w : ↥(language X (n+1))) : ↥(language X n) :=
  ⟨fun i => w.val i.castSucc, by
    obtain ⟨x,hx⟩ := mem_language.mp w.property
    refine mem_language.mpr ⟨x, ?_⟩
    funext i
    exact congrFun hx i.castSucc⟩

private def dst {n : ℕ} (w : ↥(language X (n+1))) : ↥(language X n) :=
  ⟨fun i => w.val i.succ, by
    obtain ⟨x,hx⟩ := mem_language.mp w.property
    refine mem_language.mpr ⟨shift hX 1 x, ?_⟩
    rw [block_shift, add_zero]
    funext i
    simpa [block, Int.add_comm] using congrFun hx i.succ⟩

private lemma src_vertex {n : ℕ} (x : X) (t : ℤ) :
    src (vertex hX (n+1) x t) = vertex hX n x t := rfl

private lemma dst_vertex {n : ℕ} (x : X) (t : ℤ) :
    dst hX (vertex hX (n+1) x t) = vertex hX n x (t+1) := by
  apply Subtype.ext
  funext i
  simp only [dst, vertex, block, Fin.val_succ, Int.natCast_add, Int.cast_ofNat_Int]
  apply congrArg x.val
  omega

include hX in
private lemma controlled_repetitions (hmin : Minimal X) (x₀ : X) {C q : ℕ}
    (hc : (language X (q+1)).card ≤ (language X q).card + C) :
    ∃ D : Finset ℕ, D.card ≤ ((C+1)*a) ^ (C+1) * (C+2) * (C+2) ∧
      ∀ x : X, ∃ s d : ℕ, s ≤ (C+2) * (language X q).card ∧
        0 < d ∧ d ∈ D ∧ block q x.val s = block q x.val (s+d) := by
  classical
  let V := ↥(language X q)
  let E := ↥(language X (q+1))
  have hs : Function.Surjective (src : E → V) := by
    intro w
    obtain ⟨x,rfl⟩ := coe_vertex hX w
    exact ⟨vertex hX (q+1) x 0, src_vertex hX x 0⟩
  let pick (w : V) : E := (hs w).choose
  have hp (w : V) : src (pick w) = w := (hs w).choose_spec
  let extra := {b : E // b ≠ pick (src b)}
  have hExtra : Fintype.card extra ≤ C := by
    let pickEquiv : V ≃ {b : E // b = pick (src b)} :=
      { toFun := fun w => ⟨pick w, by rw [hp]⟩
        invFun := fun b => src b.val
        left_inv := hp
        right_inv := fun b => Subtype.ext b.property.symm }
    have hcard := Fintype.card_congr pickEquiv
    have hdiff := Fintype.card_subtype_compl (fun b : E => b = pick (src b))
    change Fintype.card extra = _ at hdiff
    have hsize : Fintype.card E ≤ Fintype.card V + C := by simpa [E,V] using hc
    omega
  let marker := vertex hX q x₀ 0
  let mark (w : V) := w = marker ∨ ∃ b : extra, src b.val = w
  let mapMark (o : Option extra) : {w : V // mark w} :=
    match o with
    | none => ⟨marker, Or.inl rfl⟩
    | some b => ⟨src b.val, Or.inr ⟨b,rfl⟩⟩
  have hmark : Fintype.card {w : V // mark w} ≤ C+1 := by
    have h : Function.Surjective mapMark := by
      intro w
      rcases w.property with h | ⟨b,h⟩
      · exact ⟨none, Subtype.ext h.symm⟩
      · exact ⟨some b, Subtype.ext h⟩
    exact (Fintype.card_le_of_surjective mapMark h).trans (by simpa using Nat.succ_le_succ hExtra)
  have hmarkedEdge : Fintype.card {b : E // mark (src b)} ≤ (C+1)*a := by
    let g (b : {b : E // mark (src b)}) : {w : V // mark w} × Fin a :=
      (⟨src b.val,b.property⟩, b.val.val (Fin.last q))
    have inject : Function.Injective g := by
      intro b b' he
      have hfirst := congrArg (fun p : {w : V // mark w} × Fin a => p.1.val) he
      have hlast := congrArg Prod.snd he
      apply Subtype.ext
      apply Subtype.ext
      funext i
      refine Fin.lastCases hlast (fun j => ?_) i
      exact congrFun (congrArg Subtype.val hfirst) j
    exact (Fintype.card_le_of_injective g inject).trans (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ hmark)
  have hdet (b b' : E) (he : src b = src b') (hm : ¬ mark (src b)) :
      dst hX b = dst hX b' := by
    have unique (c : E) (h : src c = src b) : c = pick (src b) := by
      by_contra hne
      exact hm (Or.inr ⟨⟨c, by rwa [h]⟩, h⟩)
    rw [unique b rfl, unique b' he.symm]
  have hrec (x : X) (t : ℕ) : ∃ k : ℕ, mark (vertex hX q x ((t+k : ℕ) : ℤ)) := by
    obtain ⟨M,hM⟩ := hmin q x₀
    obtain ⟨k,_,hk⟩ := hM (shift hX t x)
    refine ⟨k, Or.inl (Subtype.ext ?_)⟩
    rw [block_shift] at hk
    simpa [vertex, marker] using hk
  obtain ⟨D,hD,hcover⟩ :=
    gap_bound (fun (x : X) t => vertex hX q x t) (fun x t => vertex hX (q+1) x t)
      src (dst hX) (fun x t => src_vertex hX x t)
      (fun x t => by simpa using dst_vertex hX (n := q) x t)
      mark hdet hrec hmark
  refine ⟨D,hD.trans ?_,?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmarkedEdge _))
  · intro x
    obtain ⟨s,d,hs,hd,hm,he⟩ := hcover x
    exact ⟨s,d,by simpa using hs,hd,hm,by simpa only [vertex, Int.natCast_add] using congrArg Subtype.val he⟩

private lemma good_length {p : ℕ → ℕ} {C : ℕ}
    (hp : ∀ n, 0 < n → p n ≤ C*n) (N : ℕ) :
    ∃ q ≥ N, p (q+1) ≤ p q + C := by
  by_contra! h
  have bound (k : ℕ) : p (N+k) ≥ (C+1)*k := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hs := h (N+k) (by omega)
        rw [Nat.mul_succ, ← Nat.add_assoc N k 1]
        omega
  let k := C*N+1
  have h1 := bound k
  have h2 := hp (N+k) (by dsimp [k]; omega)
  rw [Nat.add_mul, one_mul] at h1
  rw [Nat.mul_add] at h2
  omega

include hX in
private lemma bad_letter (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (d : ℕ) (hd : 0 < d) : ∃ y : X, y.val 0 ≠ y.val d := by
  classical
  by_contra! he
  have hper (x : X) : Function.Periodic x.val (d : ℤ) := by
    intro j
    simpa [shift, S_mo_179803.translate, eq_comm] using he (shift hX j x)
  have hm (x : X) (j : ℤ) : x.val (j % (d : ℤ)) = x.val j := by
    have h := (hper x).int_mul (j / (d : ℤ)) (j % (d : ℤ))
    change x.val (j % (d:ℤ) + j / (d:ℤ) * (d:ℤ)) = x.val (j % (d:ℤ)) at h
    rw [Int.emod_add_ediv_mul] at h
    exact h.symm
  have hinj : Function.Injective (fun x : X => block d x.val 0) := by
    intro x y h
    apply Subtype.ext
    funext j
    have hpos : 0 < (d : ℤ) := by exact_mod_cast hd
    have hj0 := Int.emod_nonneg j (ne_of_gt hpos)
    have hjd := Int.emod_lt_of_pos j hpos
    let i : Fin d := ⟨(j % (d : ℤ)).toNat, by omega⟩
    have hi : (i.val : ℤ) = j % (d : ℤ) := Int.toNat_of_nonneg hj0
    have hh := congrFun h i
    simp only [block, zero_add, hi] at hh
    rw [← hm x j, ← hm y j]
    exact hh
  let _ : Fintype X := Fintype.ofInjective _ hinj
  have hfull : (⋃ x : X, {x}) = (univ : Set X) := by ext x; simp
  have h := measure_iUnion_fintype_le μ (fun x : X => ({x} : Set X))
  rw [hfull, measure_univ] at h
  simp at h

include hX in
private lemma separated (hmin : Minimal X) (μ : Measure X)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (N : ℕ) :
    ∃ L : ℕ, ∀ q ≥ L, ∀ (x : X) (s : ℤ) (d : ℕ), 0 < d → d ≤ N →
      block q x.val s ≠ block q x.val (s+d) := by
  induction N with
  | zero => exact ⟨0,fun _ _ _ _ _ hd hd' => (by omega : False).elim⟩
  | succ N ih =>
      obtain ⟨L,hL⟩ := ih
      obtain ⟨y,hy⟩ := bad_letter hX μ (N+1) (by omega)
      obtain ⟨M,hM⟩ := hmin (N+2) y
      refine ⟨max L (M+N+2), ?_⟩
      intro q hq x s d hd hd' he
      by_cases h : d ≤ N
      · exact hL q (le_trans (le_max_left _ _) hq) x s d hd h he
      have hdEq : d = N+1 := by omega
      subst d
      obtain ⟨t,ht,heq⟩ := hM (shift hX s x)
      rw [block_shift] at heq
      have hmq : M+N+2 ≤ q := (le_max_right _ _).trans hq
      have hzero := congrFun heq (⟨0, by omega⟩ : Fin (N+2))
      have hlast := congrFun heq (⟨N+1, by omega⟩ : Fin (N+2))
      have hs := congrFun he (⟨t,by omega⟩ : Fin q)
      simp only [block, Int.zero_add, Int.add_zero, Int.natCast_add, Int.cast_ofNat_Int] at hy hzero hlast hs
      apply hy
      simpa only [Int.natCast_add, Int.cast_ofNat_Int] using
        calc
          y.val 0 = x.val (s + t) := hzero.symm
          _ = x.val (s + ((N : ℤ) + 1) + t) := hs
          _ = x.val (s + t + ((N : ℤ) + 1)) := by
            apply congrArg x.val
            omega
          _ = y.val ((N : ℤ) + 1) := hlast


private lemma shift_preserving (μ : Measure X)
    (hpres : MeasurePreserving (shift hX 1) μ μ) (n : ℕ) :
    MeasurePreserving (shift hX n) μ μ := by
  have h (k : ℕ) : (shift hX 1)^[k] = shift hX k := by
    induction k with
    | zero =>
        funext x
        apply Subtype.ext
        funext j
        simp [shift, S_mo_179803.translate]
    | succ k ih =>
        funext x
        rw [Function.iterate_succ_apply', ih]
        apply Subtype.ext
        funext j
        simp only [shift, S_mo_179803.translate, Int.natCast_add, Int.cast_ofNat_Int]
        apply congrArg x.val
        omega
  rw [← h n]
  exact hpres.iterate n

private lemma measurable_block (n : ℕ) (t : ℤ) : Measurable (fun x : X => block n x.val t) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply (t + (i.val : ℤ))).comp measurable_subtype_coe

private def cyl {m : ℕ} (w : Fin m → Fin a) : Set X := {x | block m x.val 0 = w}

private lemma measurable_cyl {m : ℕ} (w : Fin m → Fin a) :
    MeasurableSet (cyl (X := X) w) :=
  (measurable_block m 0) (measurableSet_singleton w)

private def agreement (m d : ℕ) : Set X := {x | block m x.val 0 = block m x.val d}

private lemma measurable_agreement (m d : ℕ) : MeasurableSet (agreement (X := X) m d) :=
  measurableSet_eq_fun (measurable_block m 0) (measurable_block m d)

private lemma small_cylinder (μ : Measure X) [IsProbabilityMeasure μ]
    (hpres : MeasurePreserving (shift hX 1) μ μ) {K m : ℕ} (hK : 0 < K)
    (hsep : ∀ (x : X) (s : ℤ) (d : ℕ), 0 < d → d < K →
      block m x.val s ≠ block m x.val (s+d))
    (w : Fin m → Fin a) :
    μ (cyl w) ≤ ((K : ℕ) : ℝ≥0∞)⁻¹ := by
  let times (i : Fin K) := shift hX (i.val : ℤ) ⁻¹' cyl w
  have hm i : MeasurableSet (times i) :=
    (shift_preserving hX μ hpres i.val).measurable (measurable_cyl w)
  have hdAux (i j : Fin K) (hij : i < j) : Disjoint (times i) (times j) := by
    rw [Set.disjoint_left]
    intro x hi hj
    change block m (shift hX _ x).val 0 = w at hi hj
    simp only [block_shift, add_zero] at hi hj
    have he : (i.val : ℤ) + ((j.val - i.val : ℕ) : ℤ) = j.val := by omega
    apply hsep x i.val (j.val-i.val) (by omega) (by omega)
    rw [he, hi, hj]
  have hd : Pairwise (fun i j => Disjoint (times i) (times j)) := by
    intro i j he
    rcases lt_or_gt_of_ne he with h | h
    · exact hdAux i j h
    · exact (hdAux j i h).symm
  have hs := measure_mono (μ := μ) (subset_univ (⋃ i, times i))
  rw [measure_iUnion hd hm, tsum_fintype, measure_univ] at hs
  have ht (i : Fin K) : μ (times i) = μ (cyl w) :=
    (shift_preserving hX μ hpres i.val).measure_preimage (measurable_cyl w).nullMeasurableSet
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hk0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  rw [← one_div, ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl (by simp))]
  rwa [mul_comm]

private lemma grid_point {q m P s : ℕ} (hmq : 2*m ≤ q) (hq : 2 ≤ q) (hs : s ≤ P*q) :
    ∃ j : Fin (3*P+2), s ≤ j.val * (q/2) ∧ j.val * (q/2) + m ≤ s + q := by
  let b := q/2
  have hb : 0 < b := by dsimp [b]; omega
  have hqb : q ≤ 3*b := by dsimp [b] at *; omega
  have hs' : s ≤ (3*P)*b := calc
    _ ≤ P*q := hs
    _ ≤ P*(3*b) := Nat.mul_le_mul_left _ hqb
    _ = _ := by ac_rfl
  have hj : s / b ≤ 3*P := (Nat.div_le_iff_le_mul hb).2 (by omega)
  let j : Fin (3*P+2) := ⟨s/b+1, by omega⟩
  have hmod := Nat.mod_lt s hb
  have hdiv := Nat.div_add_mod' s b
  refine ⟨j, ?_, ?_⟩
  · change s ≤ (s/b+1)*b
    rw [Nat.add_mul, one_mul]
    omega
  · change (s/b+1)*b+m ≤ s+q
    rw [Nat.add_mul, one_mul]
    dsimp [b] at *
    omega

private lemma match_from_block {q m s d t : ℕ} (x : X)
    (he : block q x.val s = block q x.val (s+d)) (hst : s ≤ t) (htq : t+m ≤ s+q) :
    x ∈ shift hX t ⁻¹' agreement m d := by
  change block m (shift hX (t : ℤ) x).val 0 = block m (shift hX (t : ℤ) x).val d
  rw [block_shift, block_shift, add_zero]
  funext i
  have hi := i.isLt
  have h := congrFun he (⟨t-s+i.val, by omega⟩ : Fin q)
  simp only [block] at h ⊢
  convert h using 1 <;> apply congrArg x.val <;> omega

/-- A single cylinder has excess self-intersection at arbitrarily large times. -/
private lemma cylinder_witness (hmin : Minimal X) (μ : Measure X) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpres : MeasurePreserving (shift hX 1) μ μ)
    (C : ℕ) (hp : ∀ n, 0 < n → (language X n).card ≤ C*n) :
    ∃ (m : ℕ) (w : Fin m → Fin a) (c : ℝ≥0∞),
      0 < μ (cyl w) ∧ μ (cyl w) < c ∧
      ∀ N : ℕ, ∃ d ≥ N, c * μ (cyl w) < μ (cyl w ∩ shift hX d ⁻¹' cyl w) := by
  classical
  obtain ⟨x₀⟩ : Nonempty X := by
    by_contra! h
    let _ : IsEmpty X := h
    have e : (univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
    have hh : μ univ = 1 := measure_univ
    rw [e, measure_empty] at hh
    exact zero_ne_one hh
  let G := ((C+1)*a) ^ (C+1) * (C+2) * (C+2)
  let P := (C+2)*C
  let J := 3*P+2
  let B := J*G
  obtain ⟨m,hm⟩ := separated hX hmin μ (B+1)
  have hsmall (w : Fin m → Fin a) : μ (cyl w) ≤ ((B+2 : ℕ) : ℝ≥0∞)⁻¹ :=
    small_cylinder hX μ hpres (K := B+2) (by omega)
      (fun x s d hd hd' => hm m le_rfl x s d hd (by omega)) w
  have hr : ((B+2 : ℕ) : ℝ≥0∞)⁻¹ < ((B+1 : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_lt_inv.mpr (by exact_mod_cast (show B+1 < B+2 by omega))
  let c : ℝ≥0∞ := ((B+1 : ℕ) : ℝ≥0∞)⁻¹
  have agreement_large (N : ℕ) : ∃ d ≥ N, c < μ (agreement m d) := by
    by_contra! hN
    obtain ⟨L,hL⟩ := separated hX hmin μ N
    obtain ⟨q,hq,hq'⟩ := good_length hp (max L (max (2*m) 2))
    have hLq : L ≤ q := (le_max_left _ _).trans hq
    have hmq : 2*m ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans hq)
    have hq2 : 2 ≤ q := (le_max_right _ _).trans ((le_max_right _ _).trans hq)
    obtain ⟨D,hD,hrep⟩ := controlled_repetitions hX hmin x₀ hq'
    let D' := D.filter fun d => N ≤ d
    have hD' : D'.card ≤ G := (Finset.card_filter_le _ _).trans hD
    let sets (p : Fin J × ↥D') := shift hX (p.1.val * (q/2) : ℕ) ⁻¹' agreement m p.2.val
    -- A repeated long block contains a grid point with room for the test word.
    have cover : (univ : Set X) ⊆ ⋃ p, sets p := by
      intro x _
      obtain ⟨s,d,hs,hd,hdD,he⟩ := hrep x
      have hNd : N ≤ d := by
        by_contra! h
        exact hL q hLq x s d hd h.le he
      have hs' : s ≤ P*q := by
        refine hs.trans ?_
        dsimp [P]
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (hp q (by omega))
      obtain ⟨j,hjt,hjq⟩ := grid_point hmq hq2 hs'
      exact mem_iUnion.mpr ⟨(j,⟨d,Finset.mem_filter.mpr ⟨hdD,hNd⟩⟩),
        match_from_block hX x he hjt hjq⟩
    have hsets (p : Fin J × ↥D') : μ (sets p) ≤ ((B+1 : ℕ) : ℝ≥0∞)⁻¹ := by
      change μ (shift hX _ ⁻¹' agreement m p.2.val) ≤ _
      rw [(shift_preserving hX μ hpres _).measure_preimage (measurable_agreement m p.2.val).nullMeasurableSet]
      exact hN _ (Finset.mem_filter.mp p.2.property).2
    have hcard : Fintype.card (Fin J × ↥D') ≤ B := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      exact Nat.mul_le_mul_left _ hD'
    have hlast : (B : ℝ≥0∞) * ((B+1 : ℕ) : ℝ≥0∞)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
      exact_mod_cast (Nat.lt_succ_self B)
    have h : (1 : ℝ≥0∞) < 1 := calc
      1 = μ univ := measure_univ.symm
      _ ≤ μ (⋃ p, sets p) := measure_mono cover
      _ ≤ ∑ p, μ (sets p) := measure_iUnion_fintype_le μ _
      _ ≤ ∑ _p : Fin J × ↥D', ((B+1 : ℕ) : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun p _ => hsets p
      _ ≤ (B : ℝ≥0∞) * ((B+1 : ℕ) : ℝ≥0∞)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hcard) _
      _ < 1 := hlast
    exact lt_irrefl 1 h

  let A := cyl (X := X) (m := m)
  let pair (d : ℕ) (w : Fin m → Fin a) := A w ∩ shift hX d ⁻¹' A w
  have hsub (d : ℕ) : agreement m d ⊆ ⋃ w, pair d w := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨block m x.val 0, rfl, ?_⟩
    change block m (shift hX _ x).val 0 = block m x.val 0
    rw [block_shift, add_zero]
    exact hx.symm
  have hsum : ∑ w : Fin m → Fin a, μ (A w) = 1 := by
    have h := sum_measure_preimage_singleton (μ := μ) (f := fun x : X => block m x.val 0)
      (Finset.univ : Finset (Fin m → Fin a)) (fun w _ => measurable_cyl w)
    rw [Finset.coe_univ, preimage_univ, measure_univ] at h
    simpa only [A, cyl, preimage, mem_singleton_iff] using h
  -- For each lag the agreement set is partitioned by its length-m word.
  -- There are finitely many such words, so one cylinder works arbitrarily late.
  have returns : ∃ w : Fin m → Fin a, ∀ N : ℕ, ∃ d ≥ N, c * μ (A w) < μ (pair d w) := by
    by_contra! hn
    choose cutoff hcutoff using hn
    obtain ⟨d,hd,hlarge⟩ := agreement_large (∑ w, cutoff w)
    have hdw (w : Fin m → Fin a) : cutoff w ≤ d :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (cutoff i)) (Finset.mem_univ w)).trans hd
    exact (not_le_of_gt hlarge) (calc
      μ (agreement m d) ≤ ∑ w, μ (pair d w) :=
        (measure_mono (hsub d)).trans (measure_iUnion_fintype_le μ _)
      _ ≤ ∑ w, c * μ (A w) := Finset.sum_le_sum fun w _ => hcutoff w d (hdw w)
      _ = c := by rw [← Finset.mul_sum, hsum, mul_one])
  obtain ⟨w,hw⟩ := returns
  refine ⟨m,w,c,?_,(hsmall w).trans_lt hr,hw⟩
  obtain ⟨d,_,hd⟩ := hw 0
  have hp : μ (pair d w) ≤ μ (A w) := measure_mono inter_subset_left
  by_contra! hzero
  exact (not_lt_of_ge (hp.trans hzero)) (lt_of_le_of_lt bot_le hd)

private lemma no_mixing (hmin : Minimal X) (μ : Measure X) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hpres : MeasurePreserving (shift hX 1) μ μ)
    (C : ℕ) (hp : ∀ n, 0 < n → (language X n).card ≤ C*n) :
    ¬ StronglyMixing hX μ := by
  intro hmix
  obtain ⟨m,w,c,hpos,hsmall,hreturn⟩ := cylinder_witness hX hmin μ hpres C hp
  have hlt : μ (cyl w) * μ (cyl w) < c * μ (cyl w) :=
    (ENNReal.mul_lt_mul_iff_left (ne_of_gt hpos) (measure_ne_top μ _)).mpr hsmall
  have hlim := hmix (cyl w) (cyl w) (measurable_cyl w) (measurable_cyl w)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const hlt)
  obtain ⟨d,hd,hbig⟩ := hreturn N
  exact lt_asymm (hN d hd) hbig

end Blocks


end OMA.P_mo_179803

theorem OMA.solution : type_of% @OMA.S_mo_179803.main := by
  intro a X hclosed hX hmin μ hprob hatoms hpres huniq hcomplex
  obtain ⟨C,hC⟩ := hcomplex
  exact OMA.P_mo_179803.no_mixing hX hmin μ hpres C hC
