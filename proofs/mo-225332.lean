import OMAStatements.S_mo_225332
import Mathlib

namespace OMA.GrSheaf
open OMA.S_mo_225332

/-! ### lists -/

theorem sorted_tail {n : Nat} {a : Fin n} {l : List (Fin n)} (h : strictlySorted (a :: l) = true) :
    strictlySorted l = true := by
  cases l with
  | nil => rfl
  | cons b r =>
    simp only [strictlySorted, Bool.and_eq_true] at h
    exact h.2

theorem sorted_head {n : Nat} : ∀ {a : Fin n} {l : List (Fin n)}, strictlySorted (a :: l) = true →
    ∀ y, y ∈ l → a.val < y.val := by
  intro a l
  induction l generalizing a with
  | nil => intro _ y hy; cases hy
  | cons b r ih =>
    intro h y hy
    simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 y hy)

theorem sorted_cons {n : Nat} {a : Fin n} {l : List (Fin n)} (h : strictlySorted l = true)
    (h' : ∀ y, y ∈ l → a.val < y.val) : strictlySorted (a :: l) = true := by
  cases l with
  | nil => rfl
  | cons b r =>
    simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h' b (List.mem_cons_self ..), h⟩

theorem dedup_sorted {n : Nat} : ∀ {l : List (Fin n)}, strictlySorted l = true → dedupAdj l = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a r ih =>
    intro h
    cases r with
    | nil => rfl
    | cons b r =>
      have hb := sorted_head h b (List.mem_cons_self ..)
      have hne : a ≠ b := fun e => Nat.lt_irrefl _ (e ▸ hb)
      simp only [dedupAdj, if_neg hne]
      rw [ih (sorted_tail h)]

theorem sorted_map {n m : Nat} {f : Fin n → Fin m} (hf : ∀ i j, i.val < j.val → (f i).val < (f j).val) :
    ∀ {l : List (Fin n)}, strictlySorted l = true → strictlySorted (l.map f) = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a r ih =>
    intro h
    refine sorted_cons (ih (sorted_tail h)) ?_
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact hf _ _ (sorted_head h z hz)

theorem sorted_two {n : Nat} {u v : Fin n} (h : u.val < v.val) : strictlySorted [u, v] = true := by
  simp [strictlySorted, h]

theorem sorted_three {n : Nat} {u v w : Fin n} (h : u.val < v.val) (h' : v.val < w.val) :
    strictlySorted [u, v, w] = true := by
  simp [strictlySorted, h, h']

theorem mem_left {n : Nat} {K : SimplicialComplex n} {u v : Fin n} (h : K.mem [u, v] = true) :
    K.mem [u] = true :=
  K.downward [u] [u, v] h (by simp) rfl (by intro x hx; simp at hx ⊢; exact Or.inl hx)

theorem mem_right {n : Nat} {K : SimplicialComplex n} {u v : Fin n} (h : K.mem [u, v] = true) :
    K.mem [v] = true :=
  K.downward [v] [u, v] h (by simp) rfl (by intro x hx; simp at hx ⊢; exact Or.inr hx)

theorem lt_of_mem {n : Nat} {K : SimplicialComplex n} {u v : Fin n} (h : K.mem [u, v] = true) :
    u.val < v.val := by
  have := (K.valid _ h).2
  simpa [strictlySorted] using this

theorem mul_congr {G : Type} [Group G] {a b c d : G} (h : a = b) (h' : c = d) : a * c = b * d := by
  rw [h, h']

/-! ### cocycles -/

theorem cext {G : Type} [Group G] {n : Nat} {K : SimplicialComplex n} :
    ∀ {c c' : Cocycle G K}, (∀ u v h m, c.val u v h m = c'.val u v h m) → c = c' := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  have : a = b := by
    funext u v h1 h2
    exact h u v h1 h2
  subst this
  rfl

theorem val_congr {G : Type} [Group G] {n : Nat} {K : SimplicialComplex n} (c : Cocycle G K)
    {u v u' v' : Fin n} (hu : u = u') (hv : v = v') (h : u.val < v.val) (m : K.mem [u, v] = true)
    (h' : u'.val < v'.val) (m' : K.mem [u', v'] = true) : c.val u v h m = c.val u' v' h' m' := by
  subst hu
  subst hv
  rfl

theorem pb_pos {G : Type} [Group G] {n m : Nat} {K : SimplicialComplex n} {L : SimplicialComplex m}
    (f : SimplicialMap K L) (c : Cocycle G L) {u v : Fin n} (h : u.val < v.val)
    (hm : K.mem [u, v] = true) (h' : (f.toFun u).val < (f.toFun v).val)
    (hm' : L.mem [f.toFun u, f.toFun v] = true) :
    (cocyclePullback f c).val u v h hm = c.val (f.toFun u) (f.toFun v) h' hm' := by
  simp only [cocyclePullback]
  rw [dif_pos h']

theorem pb_neg {G : Type} [Group G] {n m : Nat} {K : SimplicialComplex n} {L : SimplicialComplex m}
    (f : SimplicialMap K L) (c : Cocycle G L) {u v : Fin n} (h : u.val < v.val)
    (hm : K.mem [u, v] = true) (h' : ¬ (f.toFun u).val < (f.toFun v).val) :
    (cocyclePullback f c).val u v h hm = 1 := by
  simp only [cocyclePullback]
  rw [dif_neg h']

theorem map_edge {n m : Nat} {K : SimplicialComplex n} {L : SimplicialComplex m}
    (f : SimplicialMap K L) {u v : Fin n} (hm : K.mem [u, v] = true)
    (h' : (f.toFun u).val < (f.toFun v).val) : L.mem [f.toFun u, f.toFun v] = true := by
  have h := f.map_mem _ hm
  have hne : f.toFun u ≠ f.toFun v := fun e => Nat.lt_irrefl _ (e ▸ h')
  simpa only [List.map, dedupAdj, if_neg hne] using h

/-- The trivial cocycle. -/
def triv (G : Type) [Group G] {n : Nat} (K : SimplicialComplex n) : Cocycle G K where
  val := fun _ _ _ _ => 1
  cocycle := fun _ _ _ _ _ _ => one_mul 1

/-- Coboundary of a vertex function. -/
def cob {G : Type} [Group G] {n : Nat} (K : SimplicialComplex n) (p : Fin n → G) : Cocycle G K where
  val := fun u v _ _ => (p u)⁻¹ * p v
  cocycle := fun u v w _ _ _ => by
    rw [mul_assoc, mul_inv_cancel_left]

/-- Signed value from the vertex `k`. -/
def pot {G : Type} [Group G] {n : Nat} {K : SimplicialComplex n} (c : Cocycle G K) (k x : Fin n) : G :=
  if h : k.val < x.val then (if m : K.mem [k, x] = true then c.val k x h m else 1)
  else if h : x.val < k.val then (if m : K.mem [x, k] = true then (c.val x k h m)⁻¹ else 1)
  else 1

theorem inv_eq_of {G : Type} [Group G] {a b : G} (h : a * b = 1) : a⁻¹ = b := by
  apply mul_left_cancel (a := a)
  rw [mul_inv_cancel, h]

theorem inv_inv' {G : Type} [Group G] (a : G) : (a⁻¹)⁻¹ = a := inv_eq_of (inv_mul_cancel a)

theorem pot_self {G : Type} [Group G] {n : Nat} {K : SimplicialComplex n} (c : Cocycle G K) (k : Fin n) :
    pot c k k = 1 := by
  simp [pot]

theorem pot_gt {G : Type} [Group G] {n : Nat} {K : SimplicialComplex n} (c : Cocycle G K) {k x : Fin n}
    (h : k.val < x.val) (m : K.mem [k, x] = true) : pot c k x = c.val k x h m := by
  simp only [pot]
  rw [dif_pos h, dif_pos m]

theorem pot_lt {G : Type} [Group G] {n : Nat} {K : SimplicialComplex n} (c : Cocycle G K) {k x : Fin n}
    (h : x.val < k.val) (m : K.mem [x, k] = true) : pot c k x = (c.val x k h m)⁻¹ := by
  simp only [pot]
  rw [dif_neg (Nat.lt_asymm h), dif_pos h, dif_pos m]

/-- A cocycle is the coboundary of its potential, on every edge joined to `k`. -/
theorem pot_edge {G : Type} [Group G] {n : Nat} {K : SimplicialComplex n} (c : Cocycle G K) (k : Fin n)
    {u v : Fin n} (h : u.val < v.val) (m : K.mem [u, v] = true)
    (ht : (k ≠ u → k ≠ v → ∀ t : List (Fin n), strictlySorted t = true → t.length = 3 → u ∈ t → v ∈ t →
      k ∈ t → K.mem t = true)) :
    (pot c k u)⁻¹ * pot c k v = c.val u v h m := by
  by_cases h1 : k = u
  · subst h1
    rw [pot_self, pot_gt c h m, inv_one, one_mul]
  by_cases h2 : k = v
  · subst h2
    rw [pot_self, pot_lt c h m, inv_inv', mul_one]
  have hk := ht h1 h2
  have h1' : k.val ≠ u.val := fun e => h1 (Fin.ext e)
  have h2' : k.val ≠ v.val := fun e => h2 (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne h1' with h3 | h3
  · have hT := hk [k, u, v] (sorted_three h3 h) rfl (by simp) (by simp) (by simp)
    have e := c.cocycle k u v h3 h hT
    have m1 := K.downward [k, u] [k, u, v] hT (by simp) (sorted_two h3)
      (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)
    have m2 := K.downward [k, v] [k, u, v] hT (by simp) (sorted_two (Nat.lt_trans h3 h))
      (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)
    rw [pot_gt c h3 m1, pot_gt c (Nat.lt_trans h3 h) m2, ← e, inv_mul_cancel_left]
  · rcases Nat.lt_or_gt_of_ne h2' with h4 | h4
    · have hT := hk [u, k, v] (sorted_three h3 h4) rfl (by simp) (by simp) (by simp)
      have e := c.cocycle u k v h3 h4 hT
      have m1 := K.downward [u, k] [u, k, v] hT (by simp) (sorted_two h3)
        (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)
      have m2 := K.downward [k, v] [u, k, v] hT (by simp) (sorted_two h4)
        (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)
      rw [pot_lt c h3 m1, pot_gt c h4 m2, inv_inv', ← e]
    · have hT := hk [u, v, k] (sorted_three h h4) rfl (by simp) (by simp) (by simp)
      have e := c.cocycle u v k h h4 hT
      have m1 := K.downward [u, k] [u, v, k] hT (by simp) (sorted_two h3)
        (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)
      have m2 := K.downward [v, k] [u, v, k] hT (by simp) (sorted_two h4)
        (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)
      rw [pot_lt c h3 m1, pot_lt c h4 m2, inv_inv', ← e, mul_assoc, mul_inv_cancel, mul_one]

/-! ### the nerve is a group sheaf -/

theorem std_mem {d : Nat} {s : List (Fin (d + 1))} (h : s ≠ []) (h' : strictlySorted s = true) :
    (stdSimplex d).mem s = true := by
  simp only [OMA.S_mo_225332.stdSimplex, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  exact ⟨h, h'⟩

theorem horn_iff {d : Nat} {k : Fin (d + 1)} {s : List (Fin (d + 1))} :
    (horn d k).mem s = true ↔ s ≠ [] ∧ strictlySorted s = true ∧ s.length ≠ d + 1 ∧
      (s.length = d → k ∈ s) := by
  simp only [horn, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_eq_false_iff_ne, Bool.and_eq_false_iff, Bool.not_eq_false', List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, h3, fun h => ?_⟩
    rcases h4 with h4 | h4
    · exact absurd h h4
    · exact h4
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
    by_cases h : s.length = d
    · exact Or.inr (h4 h)
    · exact Or.inl h

theorem nerve_collapse_inj (G : Type) [Group G] (d : Nat) (hd : 2 ≤ d) (k : Fin (d + 1)) :
    Function.Injective ((nerveData G).map (hornIncl d k)) := by
  intro (s : Cocycle G (stdSimplex d)) (t : Cocycle G (stdSimplex d)) hst
  have hv : ∀ u v h (m : (horn d k).mem [u, v] = true) m', s.val u v h m' = t.val u v h m' := by
    intro u v h m m'
    have h1 := congrArg (fun c : Cocycle G (horn d k) => c.val u v h m) hst
    exact (pb_pos (hornIncl d k) s h m h m').symm.trans (h1.trans (pb_pos (hornIncl d k) t h m h m'))
  have hp : ∀ x, pot s k x = pot t k x := by
    intro x
    by_cases h1 : k.val < x.val
    · have m : (horn d k).mem [k, x] = true :=
        horn_iff.2 ⟨by simp, sorted_two h1, by simp; omega, by simp⟩
      have m' := std_mem (d := d) (s := [k, x]) (by simp) (sorted_two h1)
      rw [pot_gt s h1 m', pot_gt t h1 m', hv k x h1 m m']
    by_cases h2 : x.val < k.val
    · have m : (horn d k).mem [x, k] = true :=
        horn_iff.2 ⟨by simp, sorted_two h2, by simp; omega, by simp⟩
      have m' := std_mem (d := d) (s := [x, k]) (by simp) (sorted_two h2)
      rw [pot_lt s h2 m', pot_lt t h2 m', hv x k h2 m m']
    · have : x = k := Fin.ext (by omega)
      rw [this, pot_self, pot_self]
  apply cext
  intro u v h m
  have hT : ∀ t : List (Fin (d + 1)), strictlySorted t = true → t.length = 3 → u ∈ t → v ∈ t →
      k ∈ t → (stdSimplex d).mem t = true := fun t ht _ hu _ _ =>
    std_mem (by intro e; rw [e] at hu; cases hu) ht
  rw [← pot_edge s k h m (fun _ _ => hT), ← pot_edge t k h m (fun _ _ => hT), hp, hp]

theorem nerve_collapse_surj (G : Type) [Group G] (d : Nat) (_ : 2 ≤ d) (k : Fin (d + 1)) :
    Function.Surjective ((nerveData G).map (hornIncl d k)) := by
  intro (c : Cocycle G (horn d k))
  refine ⟨cob (stdSimplex d) (pot c k), ?_⟩
  apply cext
  intro u v h m
  have m' := std_mem (d := d) (s := [u, v]) (by simp) (sorted_two h)
  refine (pb_pos (hornIncl d k) (cob (stdSimplex d) (pot c k)) h m h m').trans ?_
  refine pot_edge c k h m ?_
  intro h1 h2 t ht hl hu hv hk
  refine horn_iff.2 ⟨(by intro e; rw [e] at hu; cases hu), ht, ?_, fun _ => hk⟩
  intro e
  have hd2 : d = 2 := by omega
  have := (horn_iff.1 m).2.2.2 (by simp [hd2])
  simp at this
  rcases this with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

theorem incl_val {G : Type} [Group G] {n : Nat} {L K : SimplicialComplex n}
    (hsub : ∀ s, L.mem s = true → K.mem s = true) (c : Cocycle G K) {u v : Fin n} (h : u.val < v.val)
    (m : L.mem [u, v] = true) :
    (cocyclePullback (subIncl L K hsub) c).val u v h m = c.val u v h (hsub _ m) :=
  pb_pos (subIncl L K hsub) c h m h (hsub _ m)

theorem nerve_glue (G : Type) [Group G] {n : Nat} (K₁ K₂ : SimplicialComplex n)
    (a : Cocycle G K₁) (b : Cocycle G K₂)
    (hab : cocyclePullback (interLeft K₁ K₂) a = cocyclePullback (interRight K₁ K₂) b) :
    ∃ c : Cocycle G (union K₁ K₂), cocyclePullback (unionInl K₁ K₂) c = a ∧
      cocyclePullback (unionInr K₁ K₂) c = b := by
  have hc : ∀ u v h m1 m2, a.val u v h m1 = b.val u v h m2 := by
    intro u v h m1 m2
    have m : (inter K₁ K₂).mem [u, v] = true := by simp [inter, m1, m2]
    have h1 := congrArg (fun c : Cocycle G (inter K₁ K₂) => c.val u v h m) hab
    exact (incl_val _ a h m).symm.trans (h1.trans (incl_val _ b h m))
  have hor : ∀ s, (union K₁ K₂).mem s = true → K₁.mem s = true ∨ K₂.mem s = true := by
    intro s h
    simpa [union] using h
  let V : (u v : Fin n) → u.val < v.val → (union K₁ K₂).mem [u, v] = true → G := fun u v h m =>
    if m1 : K₁.mem [u, v] = true then a.val u v h m1
    else b.val u v h ((hor _ m).resolve_left m1)
  have V1 : ∀ u v h m m1, V u v h m = a.val u v h m1 := fun u v h m m1 => dif_pos m1
  have V2 : ∀ u v h m m2, V u v h m = b.val u v h m2 := by
    intro u v h m m2
    by_cases m1 : K₁.mem [u, v] = true
    · rw [V1 u v h m m1, hc u v h m1 m2]
    · exact dif_neg m1
  refine ⟨⟨V, ?_⟩, ?_, ?_⟩
  · intro u v w huv hvw hT
    have s1 : ∀ x, x ∈ [u, v] → x ∈ [u, v, w] := by
      intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
    have s2 : ∀ x, x ∈ [v, w] → x ∈ [u, v, w] := by
      intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
    have s3 : ∀ x, x ∈ [u, w] → x ∈ [u, v, w] := by
      intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp
    rcases hor _ hT with hT | hT
    · have e1 := K₁.downward [u, v] _ hT (by simp) (sorted_two huv) s1
      have e2 := K₁.downward [v, w] _ hT (by simp) (sorted_two hvw) s2
      have e3 := K₁.downward [u, w] _ hT (by simp) (sorted_two (Nat.lt_trans huv hvw)) s3
      have U : ∀ s, K₁.mem s = true → (union K₁ K₂).mem s = true := fun s h => by simp [union, h]
      exact (mul_congr (V1 u v huv (U _ e1) e1) (V1 v w hvw (U _ e2) e2)).trans
        ((a.cocycle u v w huv hvw hT).trans (V1 u w _ (U _ e3) e3).symm)
    · have e1 := K₂.downward [u, v] _ hT (by simp) (sorted_two huv) s1
      have e2 := K₂.downward [v, w] _ hT (by simp) (sorted_two hvw) s2
      have e3 := K₂.downward [u, w] _ hT (by simp) (sorted_two (Nat.lt_trans huv hvw)) s3
      have U : ∀ s, K₂.mem s = true → (union K₁ K₂).mem s = true := fun s h => by simp [union, h]
      exact (mul_congr (V2 u v huv (U _ e1) e1) (V2 v w hvw (U _ e2) e2)).trans
        ((b.cocycle u v w huv hvw hT).trans (V2 u w _ (U _ e3) e3).symm)
  · apply cext
    intro u v h m
    exact (incl_val _ _ h m).trans (V1 _ _ _ (by simp [union, m]) m)
  · apply cext
    intro u v h m
    exact (incl_val _ _ h m).trans (V2 _ _ _ (by simp [union, m]) m)

theorem nerve_sheaf (G : Type) [Group G] : IsGroupSheaf (nerveData G) where
  map_id := by
    intro n K s
    apply cext
    intro u v h m
    exact pb_pos (SimplicialMap.id K) s h m h m
  map_comp := by
    intro n m k K L M g f s
    apply cext
    intro u v h hm
    by_cases h1 : (f.toFun u).val < (f.toFun v).val
    · have m1 := map_edge f hm h1
      by_cases h2 : (g.toFun (f.toFun u)).val < (g.toFun (f.toFun v)).val
      · have m2 := map_edge g m1 h2
        refine (pb_pos (SimplicialMap.comp g f) s h hm h2 m2).trans ?_
        refine Eq.symm ((pb_pos f (cocyclePullback g s) h hm h1 m1).trans ?_)
        exact pb_pos g s h1 m1 h2 m2
      · refine (pb_neg (SimplicialMap.comp g f) s h hm h2).trans ?_
        refine Eq.symm ((pb_pos f (cocyclePullback g s) h hm h1 m1).trans ?_)
        exact pb_neg g s h1 m1 h2
    · have h2 : ¬ (g.toFun (f.toFun u)).val < (g.toFun (f.toFun v)).val :=
        Nat.not_lt.2 (g.mono _ _ (Nat.not_lt.1 h1))
      refine (pb_neg (SimplicialMap.comp g f) s h hm h2).trans ?_
      exact (pb_neg f (cocyclePullback g s) h hm h1).symm
  map_congr := by
    intro n m K L f g hfg s
    apply cext
    intro u v h hm
    have hu := hfg u (mem_left hm)
    have hv := hfg v (mem_right hm)
    by_cases h1 : (f.toFun u).val < (f.toFun v).val
    · have h2 : (g.toFun u).val < (g.toFun v).val := by rw [← hu, ← hv]; exact h1
      refine (pb_pos f s h hm h1 (map_edge f hm h1)).trans ?_
      refine Eq.symm ((pb_pos g s h hm h2 (map_edge g hm h2)).trans ?_)
      exact val_congr s hu.symm hv.symm _ _ _ _
    · have h2 : ¬ (g.toFun u).val < (g.toFun v).val := by rw [← hu, ← hv]; exact h1
      exact (pb_neg f s h hm h1).trans (pb_neg g s h hm h2).symm
  empty_unique := by
    intro n
    refine ⟨⟨triv G _⟩, ?_⟩
    intro a b
    apply cext
    intro u v h m
    exact absurd m (by simp [emptyComplex])
  point_unique := by
    refine ⟨⟨triv G _⟩, ?_⟩
    intro a b
    apply cext
    intro u v h m
    omega
  glue := by
    intro n K₁ K₂
    constructor
    · intro s t hst
      have h1 := congrArg (fun p => p.1.1) hst
      have h2 := congrArg (fun p => p.1.2) hst
      apply cext
      intro u v h m
      have hor : K₁.mem [u, v] = true ∨ K₂.mem [u, v] = true := by simpa [union] using m
      rcases hor with m' | m'
      · have h3 := congrArg (fun c : Cocycle G K₁ => c.val u v h m') h1
        exact (incl_val _ s h m').symm.trans (h3.trans (incl_val _ t h m'))
      · have h3 := congrArg (fun c : Cocycle G K₂ => c.val u v h m') h2
        exact (incl_val _ s h m').symm.trans (h3.trans (incl_val _ t h m'))
    · rintro ⟨⟨a, b⟩, hab⟩
      obtain ⟨c, h1, h2⟩ := nerve_glue G K₁ K₂ a b hab
      refine ⟨c, ?_⟩
      apply Subtype.ext
      exact Prod.ext h1 h2
  collapse_bij := fun d hd k => ⟨nerve_collapse_inj G d hd k, nerve_collapse_surj G d hd k⟩

theorem part1 (G : Type) [Group G] :
    IsGroupSheaf (nerveData G) ∧ Function.Bijective (nerveEdgeEval G) ∧
      (∀ (d : Nat), d ≤ 1 → ∀ (k : Fin (d + 1)),
        Function.Surjective ((nerveData G).map (hornIncl d k))) := by
  have m0 : (stdSimplex 1).mem [(⟨0, by omega⟩ : Fin (1 + 1)), ⟨1, by omega⟩] = true := by decide
  refine ⟨nerve_sheaf G, ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    apply cext
    intro u v h m
    have hu : u = ⟨0, by omega⟩ := Fin.ext (by have := v.isLt; show u.val = 0; omega)
    have hv : v = ⟨1, by omega⟩ := Fin.ext (by have := v.isLt; show v.val = 1; omega)
    exact (val_congr a hu hv h m Nat.zero_lt_one m0).trans
      (hab.trans (val_congr b hu hv h m Nat.zero_lt_one m0).symm)
  · intro g
    refine ⟨cob (stdSimplex 1) (fun i => if i.val = 0 then 1 else g), ?_⟩
    show ((1 : G))⁻¹ * g = g
    rw [inv_one, one_mul]
  · intro d hd k c
    refine ⟨triv G _, ?_⟩
    apply cext
    intro u v h m
    exfalso
    have h1 := horn_iff.1 m
    have h2 : [u, v].length = 2 := rfl
    have hu := u.isLt
    have hv := v.isLt
    rw [h2] at h1
    have := h1.2.2.1
    omega

/-! ### more on sorted lists -/

theorem sorted_filter {n : Nat} (p : Fin n → Bool) : ∀ {l : List (Fin n)}, strictlySorted l = true →
    strictlySorted (l.filter p) = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a r ih =>
    intro h
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp]
      exact sorted_cons (ih (sorted_tail h)) fun y hy => sorted_head h y (List.mem_filter.1 hy).1
    · rw [List.filter_cons_of_neg hp]
      exact ih (sorted_tail h)

theorem sorted_ext {n : Nat} : ∀ {l l' : List (Fin n)}, strictlySorted l = true →
    strictlySorted l' = true → (∀ x, x ∈ l ↔ x ∈ l') → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' _ _ h
    cases l' with
    | nil => rfl
    | cons b r => exact absurd ((h b).2 (List.mem_cons_self ..)) (by simp)
  | cons a r ih =>
    intro l' h1 h2 h
    cases l' with
    | nil => exact absurd ((h a).1 (List.mem_cons_self ..)) (by simp)
    | cons b r' =>
      have hab : a = b := by
        rcases List.mem_cons.1 ((h a).1 (List.mem_cons_self ..)) with e | e
        · exact e
        rcases List.mem_cons.1 ((h b).2 (List.mem_cons_self ..)) with e' | e'
        · exact e'.symm
        have h3 := sorted_head h2 a e
        have h4 := sorted_head h1 b e'
        omega
      subst hab
      congr 1
      refine ih (sorted_tail h1) (sorted_tail h2) fun x => ?_
      constructor
      · intro hx
        rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e | e
        · subst e; exact absurd (sorted_head h1 x hx) (Nat.lt_irrefl _)
        · exact e
      · intro hx
        rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e | e
        · subst e; exact absurd (sorted_head h2 x hx) (Nat.lt_irrefl _)
        · exact e

theorem sorted_len {n : Nat} : ∀ {l l' : List (Fin n)}, strictlySorted l = true →
    strictlySorted l' = true → (∀ x, x ∈ l → x ∈ l') → l.length ≤ l'.length := by
  intro l l' h1 h2 h
  have h3 : l = l'.filter (fun x => decide (x ∈ l)) := by
    refine sorted_ext h1 (sorted_filter _ h2) fun x => ?_
    rw [List.mem_filter]
    constructor
    · intro hx; exact ⟨h x hx, by simpa using hx⟩
    · intro hx; simpa using hx.2
  rw [h3]
  exact List.length_filter_le _ _

theorem sorted_eq_of_len {n : Nat} {l l' : List (Fin n)} (h1 : strictlySorted l = true)
    (h2 : strictlySorted l' = true) (h : ∀ x, x ∈ l → x ∈ l') (hl : l'.length ≤ l.length) : l = l' := by
  have h3 : l = l'.filter (fun x => decide (x ∈ l)) := by
    refine sorted_ext h1 (sorted_filter _ h2) fun x => ?_
    rw [List.mem_filter]
    constructor
    · intro hx; exact ⟨h x hx, by simpa using hx⟩
    · intro hx; simpa using hx.2
  have h4 : (l'.filter (fun x => decide (x ∈ l))).length = l'.length := by
    have := List.length_filter_le (fun x => decide (x ∈ l)) l'
    rw [← h3] at this ⊢
    omega
  have h5 := List.length_filter_eq_length_iff.1 h4
  refine sorted_ext h1 h2 fun x => ⟨h x, fun hx => ?_⟩
  simpa using h5 x hx

/-! ### complexes -/

theorem complex_ext {n : Nat} : ∀ {K L : SimplicialComplex n},
    (∀ s, K.mem s = true ↔ L.mem s = true) → K = L := by
  rintro ⟨a, _, _⟩ ⟨b, _, _⟩ h
  have : a = b := by
    funext s
    have := h s
    simp only at this
    cases h1 : a s <;> cases h2 : b s <;> simp_all
  subst this
  rfl

def StrictF {m n : Nat} (f : Fin m → Fin n) : Prop := ∀ i j : Fin m, i.val < j.val → (f i).val < (f j).val

theorem StrictF.inj {m n : Nat} {f : Fin m → Fin n} (hf : StrictF f) {i j : Fin m} (h : f i = f j) :
    i = j := by
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with h1 | h1 | h1
  · exact absurd (hf i j h1) (by rw [h]; exact Nat.lt_irrefl _)
  · exact h1
  · exact absurd (hf j i h1) (by rw [h]; exact Nat.lt_irrefl _)

theorem StrictF.le {m n : Nat} {f : Fin m → Fin n} (hf : StrictF f) {i j : Fin m} (h : i.val ≤ j.val) :
    (f i).val ≤ (f j).val := by
  rcases Nat.lt_or_eq_of_le h with h1 | h1
  · exact Nat.le_of_lt (hf i j h1)
  · rw [Fin.ext h1] <;> exact Nat.le_refl _

open Classical in
/-- Image of a complex under a strictly increasing vertex map. -/
noncomputable def img {m n : Nat} (f : Fin m → Fin n) (hf : StrictF f) (X : SimplicialComplex m) :
    SimplicialComplex n where
  mem := fun s => decide (∃ t, X.mem t = true ∧ t.map f = s)
  valid := by
    intro s h
    obtain ⟨t, ht, rfl⟩ := of_decide_eq_true h
    have hv := X.valid t ht
    exact ⟨by intro e; exact hv.1 (List.map_eq_nil_iff.1 e), sorted_map hf hv.2⟩
  downward := by
    intro s t' ht' hne hs hsub
    obtain ⟨t, ht, rfl⟩ := of_decide_eq_true ht'
    have hv := X.valid t ht
    have e : (t.filter (fun x => decide (f x ∈ s))).map f = s := by
      refine sorted_ext (sorted_map hf (sorted_filter _ hv.2)) hs fun x => ?_
      constructor
      · intro hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        simpa using (List.mem_filter.1 hz).2
      · intro hx
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (hsub x hx)
        exact List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hz, by simpa using hx⟩, rfl⟩
    refine decide_eq_true ⟨_, X.downward _ t ht ?_ (sorted_filter _ hv.2)
      (fun x hx => (List.mem_filter.1 hx).1), e⟩
    intro h0
    rw [h0] at e
    exact hne e.symm

open Classical in
theorem img_iff {m n : Nat} {f : Fin m → Fin n} {hf : StrictF f} {X : SimplicialComplex m}
    {s : List (Fin n)} : (img f hf X).mem s = true ↔ ∃ t, X.mem t = true ∧ t.map f = s :=
  ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

noncomputable def toImg {m n : Nat} (f : Fin m → Fin n) (hf : StrictF f) (X : SimplicialComplex m) :
    SimplicialMap X (img f hf X) where
  toFun := f
  mono := fun _ _ h => hf.le h
  map_mem := fun s hs => by
    rw [dedup_sorted (sorted_map hf (X.valid s hs).2)]
    exact img_iff.2 ⟨s, hs, rfl⟩

theorem exists_max {d : Nat} (P : Fin (d + 1) → Prop) (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → j.val ≤ i.val := by
  have key : ∀ k (i : Fin (d + 1)), P i → d ≤ i.val + k → ∃ i, P i ∧ ∀ j, P j → j.val ≤ i.val := by
    intro k
    induction k with
    | zero =>
      intro i hi hk
      exact ⟨i, hi, fun j _ => by have := j.isLt; omega⟩
    | succ k ih =>
      intro i hi hk
      by_cases h : ∃ j, P j ∧ i.val < j.val
      · obtain ⟨j, hj, hij⟩ := h
        exact ih j hj (by omega)
      · exact ⟨i, hi, fun j hj => Nat.not_lt.1 fun h' => h ⟨j, hj, h'⟩⟩
  obtain ⟨i, hi⟩ := h
  exact key d i hi (by omega)

open Classical in
noncomputable def ret {d n : Nat} (f : Fin (d + 1) → Fin n) (x : Fin n) : Fin (d + 1) :=
  if h : ∃ i, (f i).val ≤ x.val then Classical.choose (exists_max _ h) else ⟨0, Nat.succ_pos d⟩

theorem ret_f {d n : Nat} {f : Fin (d + 1) → Fin n} (hf : StrictF f) (i : Fin (d + 1)) :
    ret f (f i) = i := by
  have h : ∃ j, (f j).val ≤ (f i).val := ⟨i, Nat.le_refl _⟩
  have hs := Classical.choose_spec (exists_max _ h)
  have e : ret f (f i) = Classical.choose (exists_max _ h) := dif_pos h
  rw [e]
  apply Fin.ext
  refine Nat.le_antisymm ?_ (hs.2 i (Nat.le_refl _))
  refine Nat.not_lt.1 fun h' => ?_
  have := hf _ _ h'
  omega

theorem ret_mono {d n : Nat} (f : Fin (d + 1) → Fin n) (x y : Fin n) (hxy : x.val ≤ y.val) :
    (ret f x).val ≤ (ret f y).val := by
  by_cases h : ∃ j, (f j).val ≤ x.val
  · have h' : ∃ j, (f j).val ≤ y.val := by
      obtain ⟨j, hj⟩ := h; exact ⟨j, Nat.le_trans hj hxy⟩
    have e : ret f x = Classical.choose (exists_max _ h) := dif_pos h
    have e' : ret f y = Classical.choose (exists_max _ h') := dif_pos h'
    rw [e, e']
    exact (Classical.choose_spec (exists_max _ h')).2 _
      (Nat.le_trans (Classical.choose_spec (exists_max _ h)).1 hxy)
  · have e : ret f x = ⟨0, Nat.succ_pos d⟩ := dif_neg h
    rw [e]
    exact Nat.zero_le _

noncomputable def fromImg {d n : Nat} (f : Fin (d + 1) → Fin n) (hf : StrictF f)
    (X : SimplicialComplex (d + 1)) : SimplicialMap (img f hf X) X where
  toFun := ret f
  mono := ret_mono f
  map_mem := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := img_iff.1 hs
    have e : (t.map f).map (ret f) = t := by
      rw [List.map_map]
      have : (ret f ∘ f) = id := funext fun i => ret_f hf i
      rw [this, List.map_id]
    rw [e, dedup_sorted (X.valid t ht).2]
    exact ht

/-! ### bijections -/

theorem bij_comp {α β γ : Type} {f : α → β} {g : β → γ} (hf : Function.Bijective f)
    (hg : Function.Bijective g) : Function.Bijective (fun x => g (f x)) := by
  constructor
  · intro a b h
    exact hf.1 (hg.1 h)
  · intro c
    obtain ⟨b, rfl⟩ := hg.2 c
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨a, rfl⟩

/-- Two out of three in a square `c ∘ x = b ∘ a`. -/
theorem bij_square {α β γ δ : Type} {a : α → β} {b : β → δ} {x : α → γ} {c : γ → δ}
    (h : ∀ s, c (x s) = b (a s)) (ha : Function.Bijective a) (hb : Function.Bijective b)
    (hc : Function.Bijective c) : Function.Bijective x := by
  constructor
  · intro s t hst
    apply ha.1
    apply hb.1
    rw [← h, ← h, hst]
  · intro y
    obtain ⟨u, hu⟩ := hb.2 (c y)
    obtain ⟨s, rfl⟩ := ha.2 u
    refine ⟨s, hc.1 ?_⟩
    rw [h, hu]

section
variable {F : SimplicialData} (hF : IsGroupSheaf F)
include hF

theorem iso_bij {n m : Nat} {K : SimplicialComplex n} {L : SimplicialComplex m} (f : SimplicialMap K L)
    (g : SimplicialMap L K) (h1 : ∀ x, K.mem [x] = true → g.toFun (f.toFun x) = x)
    (h2 : ∀ x, L.mem [x] = true → f.toFun (g.toFun x) = x) : Function.Bijective (F.map f) := by
  have e1 : ∀ s, F.map g (F.map f s) = s := by
    intro s
    rw [← hF.map_comp f g s, hF.map_congr (SimplicialMap.comp f g) (SimplicialMap.id L) h2 s, hF.map_id]
  have e2 : ∀ s, F.map f (F.map g s) = s := by
    intro s
    rw [← hF.map_comp g f s, hF.map_congr (SimplicialMap.comp g f) (SimplicialMap.id K) h1 s, hF.map_id]
  constructor
  · intro a b h
    rw [← e1 a, ← e1 b, h]
  · intro b
    exact ⟨F.map g b, e2 b⟩

theorem toImg_bij {d n : Nat} (f : Fin (d + 1) → Fin n) (hf : StrictF f)
    (X : SimplicialComplex (d + 1)) : Function.Bijective (F.map (toImg f hf X)) := by
  refine iso_bij hF (toImg f hf X) (fromImg f hf X) (fun x _ => ret_f hf x) ?_
  intro y hy
  obtain ⟨t, ht, h⟩ := img_iff.1 hy
  cases t with
  | nil => cases h
  | cons a r =>
    have hya : f a = y := by
      simp only [List.map_cons, List.cons.injEq] at h
      exact h.1
    rw [← hya]
    exact congrArg f (ret_f hf a)

theorem glue_restrict {n : Nat} (L I : SimplicialComplex n)
    (h : Function.Bijective (F.map (interRight L I))) : Function.Bijective (F.map (unionInl L I)) := by
  have hsq : ∀ s : F.sec (union L I),
      F.map (interLeft L I) (F.map (unionInl L I) s) = F.map (interRight L I) (F.map (unionInr L I) s) := by
    intro s
    rw [← hF.map_comp, ← hF.map_comp]
    rfl
  constructor
  · intro s t hst
    apply (hF.glue L I).1
    apply Subtype.ext
    refine Prod.ext hst ?_
    apply h.1
    show F.map (interRight L I) (F.map (unionInr L I) s) = F.map (interRight L I) (F.map (unionInr L I) t)
    rw [← hsq, ← hsq, hst]
  · intro a
    obtain ⟨b, hb⟩ := h.2 (F.map (interLeft L I) a)
    obtain ⟨s, hs⟩ := (hF.glue L I).2 ⟨(a, b), hb.symm⟩
    exact ⟨s, congrArg (fun p => p.1.1) hs⟩

omit hF in
theorem sub_congr {n : Nat} {L K K' : SimplicialComplex n} (e : K = K')
    (h : ∀ s, L.mem s = true → K.mem s = true) (h' : ∀ s, L.mem s = true → K'.mem s = true)
    (hb : Function.Bijective (F.map (subIncl L K' h'))) : Function.Bijective (F.map (subIncl L K h)) := by
  subst e
  exact hb

omit hF in
theorem sub_congr' {n : Nat} {L L' K : SimplicialComplex n} (e : L = L')
    (h : ∀ s, L.mem s = true → K.mem s = true) (h' : ∀ s, L'.mem s = true → K.mem s = true)
    (hb : Function.Bijective (F.map (subIncl L' K h'))) : Function.Bijective (F.map (subIncl L K h)) := by
  subst e
  exact hb

theorem img_sub_bij {d n : Nat} (f : Fin (d + 1) → Fin n) (hf : StrictF f)
    {X Y : SimplicialComplex (d + 1)} (h : ∀ s, X.mem s = true → Y.mem s = true)
    (hb : Function.Bijective (F.map (subIncl X Y h)))
    (h' : ∀ s, (img f hf X).mem s = true → (img f hf Y).mem s = true) :
    Function.Bijective (F.map (subIncl (img f hf X) (img f hf Y) h')) := by
  refine bij_square (a := F.map (toImg f hf Y)) (b := F.map (subIncl X Y h)) (c := F.map (toImg f hf X))
    ?_ (toImg_bij hF f hf Y) hb (toImg_bij hF f hf X)
  intro s
  rw [← hF.map_comp, ← hF.map_comp]
  rfl

theorem collapse {n d : Nat} (hd : 2 ≤ d) (k : Fin (d + 1)) (K L : SimplicialComplex n)
    (f : SimplicialMap (stdSimplex d) K) (h : IsElementaryCollapse d k K L f) :
    Function.Bijective (F.map (subIncl L K h.1)) := by
  obtain ⟨h1, hf, h3, h4⟩ := h
  have hf' : StrictF f.toFun := hf
  have hK : K = union L (img f.toFun hf' (stdSimplex d)) := by
    apply complex_ext
    intro s
    rw [h3 s, ← img_iff (hf := hf')]
    simp [union]
  have hJ : inter L (img f.toFun hf' (stdSimplex d)) = img f.toFun hf' (horn d k) := by
    apply complex_ext
    intro s
    rw [img_iff, ← h4 s, ← img_iff (hf := hf')]
    simp [inter]
  refine sub_congr hK h1 (fun s h => by simp [union, h]) ?_
  refine glue_restrict hF L (img f.toFun hf' (stdSimplex d)) ?_
  refine sub_congr' hJ _ ?_ ?_
  · intro s hs
    obtain ⟨t, ht, e⟩ := img_iff.1 hs
    exact img_iff.2 ⟨t, std_mem (horn_iff.1 ht).1 (horn_iff.1 ht).2.1, e⟩
  · exact img_sub_bij hF f.toFun hf' _ (hF.collapse_bij d hd k) _

end

theorem sorted_of_pairwise {n : Nat} : ∀ {l : List (Fin n)}, l.Pairwise (fun a b => a.val < b.val) →
    strictlySorted l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a r ih =>
    intro h
    have h' := List.pairwise_cons.1 h
    exact sorted_cons (ih h'.2) h'.1

theorem sorted_finRange (n : Nat) : strictlySorted (List.finRange n) = true :=
  sorted_of_pairwise (List.pairwise_lt_finRange n)

theorem dedup_mem {n : Nat} : ∀ (l : List (Fin n)) x, x ∈ dedupAdj l ↔ x ∈ l := by
  intro l
  induction l with
  | nil => intro x; exact Iff.rfl
  | cons a r ih =>
    intro x
    cases r with
    | nil => exact Iff.rfl
    | cons b r =>
      by_cases h : a = b
      · subst h
        simp only [dedupAdj, if_pos]
        rw [ih x]
        simp
      · simp only [dedupAdj, if_neg h]
        rw [List.mem_cons, ih x, List.mem_cons (a := x) (b := a)]

theorem dedup_weak {n : Nat} : ∀ {l : List (Fin n)}, l.Pairwise (fun a b => a.val ≤ b.val) →
    strictlySorted (dedupAdj l) = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a r ih =>
    intro h
    have h' := List.pairwise_cons.1 h
    cases r with
    | nil => rfl
    | cons b r =>
      by_cases e : a = b
      · simp only [dedupAdj, if_pos e]
        exact ih h'.2
      · simp only [dedupAdj, if_neg e]
        refine sorted_cons (ih h'.2) fun y hy => ?_
        have hab : a.val < b.val := by
          have h1 := h'.1 b (List.mem_cons_self ..)
          have h2 : a.val ≠ b.val := fun e' => e (Fin.ext e')
          omega
        rcases List.mem_cons.1 ((dedup_mem _ y).1 hy) with e' | e'
        · rw [e']; exact hab
        · exact Nat.lt_of_lt_of_le hab ((List.pairwise_cons.1 h'.2).1 y e')

theorem pairwise_of_sorted {n : Nat} : ∀ {l : List (Fin n)}, strictlySorted l = true →
    l.Pairwise (fun a b => a.val < b.val) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a r ih =>
    intro h
    exact List.pairwise_cons.2 ⟨sorted_head h, ih (sorted_tail h)⟩

/-- A map from a simplex given by its vertices, all of them in one simplex `T` of `K`. -/
def mk {d n : Nat} {K : SimplicialComplex n} (f : Fin (d + 1) → Fin n)
    (hm : ∀ i j : Fin (d + 1), i.val ≤ j.val → (f i).val ≤ (f j).val) (T : List (Fin n))
    (hT : K.mem T = true) (hf : ∀ i, f i ∈ T) : SimplicialMap (stdSimplex d) K where
  toFun := f
  mono := hm
  map_mem := fun s hs => by
    have hv := (stdSimplex d).valid s hs
    refine K.downward _ T hT ?_ (dedup_weak ?_) ?_
    · intro e
      cases s with
      | nil => exact hv.1 rfl
      | cons a r =>
        have := (dedup_mem ((a :: r).map f) (f a)).2 (by simp)
        rw [e] at this
        cases this
    · refine List.pairwise_map.2 ((pairwise_of_sorted hv.2).imp ?_)
      intro a b h
      exact hm a b (Nat.le_of_lt h)
    · intro x hx
      obtain ⟨z, _, rfl⟩ := List.mem_map.1 ((dedup_mem _ x).1 hx)
      exact hf z

def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: r => subs r ++ (subs r).map (a :: ·)

theorem mem_subs {n : Nat} : ∀ {l s : List (Fin n)}, strictlySorted l = true → strictlySorted s = true →
    (∀ x, x ∈ s → x ∈ l) → s ∈ subs l := by
  intro l
  induction l with
  | nil =>
    intro s _ _ h
    cases s with
    | nil => simp [subs]
    | cons a r => exact absurd (h a (List.mem_cons_self ..)) (by simp)
  | cons a r ih =>
    intro s hl hs h
    by_cases ha : a ∈ s
    · cases s with
      | nil => cases ha
      | cons b t =>
        have hab : b = a := by
          rcases List.mem_cons.1 ha with e | e
          · exact e.symm
          rcases List.mem_cons.1 (h b (List.mem_cons_self ..)) with e' | e'
          · exact e'
          have h1 := sorted_head hs a e
          have h2 := sorted_head hl b e'
          omega
        subst hab
        refine List.mem_append.2 (Or.inr (List.mem_map.2 ⟨t, ih (sorted_tail hl) (sorted_tail hs) ?_, rfl⟩))
        intro x hx
        rcases List.mem_cons.1 (h x (List.mem_cons_of_mem _ hx)) with e | e
        · subst e; exact absurd (sorted_head hs x hx) (Nat.lt_irrefl _)
        · exact e
    · refine List.mem_append.2 (Or.inl (ih (sorted_tail hl) hs fun x hx => ?_))
      rcases List.mem_cons.1 (h x hx) with e | e
      · subst e; exact absurd hx ha
      · exact e

theorem img_std {d n : Nat} {f : Fin (d + 1) → Fin n} {hf : StrictF f} {s : List (Fin n)} :
    (img f hf (stdSimplex d)).mem s = true ↔
      s ≠ [] ∧ strictlySorted s = true ∧ ∀ x, x ∈ s → x ∈ (List.finRange (d + 1)).map f := by
  constructor
  · intro h
    have hv := (img f hf (stdSimplex d)).valid s h
    refine ⟨hv.1, hv.2, ?_⟩
    obtain ⟨t, _, rfl⟩ := img_iff.1 h
    intro x hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨z, List.mem_finRange z, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine (img f hf (stdSimplex d)).downward s _ (img_iff.2 ⟨List.finRange (d + 1), ?_, rfl⟩) h1 h2 h3
    refine std_mem ?_ (sorted_finRange _)
    intro e
    have := List.mem_finRange (⟨0, Nat.succ_pos d⟩ : Fin (d + 1))
    rw [e] at this
    cases this

/-- Equality of complexes can be tested on the finite list of candidates. -/
theorem complex_test {n : Nat} {K L : SimplicialComplex n}
    (h : ∀ s, s ∈ subs (List.finRange n) → (K.mem s = true ↔ L.mem s = true)) : K = L := by
  apply complex_ext
  intro s
  by_cases hs : strictlySorted s = true
  · exact h s (mem_subs (sorted_finRange n) hs fun x _ => List.mem_finRange x)
  · constructor
    · intro h'; exact absurd (K.valid s h').2 hs
    · intro h'; exact absurd (L.valid s h').2 hs

theorem union_iff {n : Nat} {K L : SimplicialComplex n} {s : List (Fin n)} :
    (union K L).mem s = true ↔ K.mem s = true ∨ L.mem s = true := by
  simp [union]

theorem inter_iff {n : Nat} {K L : SimplicialComplex n} {s : List (Fin n)} :
    (inter K L).mem s = true ↔ K.mem s = true ∧ L.mem s = true := by
  simp [inter]

section
variable {F : SimplicialData} (hF : IsGroupSheaf F)
include hF

theorem comp2 {a b c d : Nat} {K : SimplicialComplex a} {L : SimplicialComplex b} {M : SimplicialComplex c}
    {M' : SimplicialComplex d}
    (g : SimplicialMap L M) (f : SimplicialMap K L) (g' : SimplicialMap M' M) (f' : SimplicialMap K M')
    (h : ∀ x, g.toFun (f.toFun x) = g'.toFun (f'.toFun x)) (s : F.sec M) :
    F.map f (F.map g s) = F.map f' (F.map g' s) := by
  rw [← hF.map_comp, ← hF.map_comp]
  exact hF.map_congr _ _ (fun x _ => h x) s

theorem comp1 {a b c : Nat} {K : SimplicialComplex a} {L : SimplicialComplex b} {M : SimplicialComplex c}
    (g : SimplicialMap L M) (f : SimplicialMap K L) (g' : SimplicialMap K M)
    (h : ∀ x, g.toFun (f.toFun x) = g'.toFun x) (s : F.sec M) :
    F.map f (F.map g s) = F.map g' s := by
  rw [← hF.map_comp]
  exact hF.map_congr _ _ (fun x _ => h x) s

theorem img_bij {d n : Nat} {f : Fin (d + 1) → Fin n} {hf : StrictF f} {X : SimplicialComplex (d + 1)}
    {C : SimplicialComplex n} (e : C = img f hf X) (q : SimplicialMap X C) (hq : ∀ x, q.toFun x = f x) :
    Function.Bijective (F.map q) := by
  subst e
  have : F.map q = F.map (toImg f hf X) := funext fun s => hF.map_congr _ _ (fun x _ => hq x) s
  rw [this]
  exact toImg_bij hF f hf X

theorem two_inj {d d' n : Nat} {f : Fin (d + 1) → Fin n} {hf : StrictF f} {g : Fin (d' + 1) → Fin n}
    {hg : StrictF g} {C : SimplicialComplex n}
    (e : C = union (img f hf (stdSimplex d)) (img g hg (stdSimplex d')))
    (q : SimplicialMap (stdSimplex d) C) (q' : SimplicialMap (stdSimplex d') C)
    (hq : ∀ x, q.toFun x = f x) (hq' : ∀ x, q'.toFun x = g x) {x y : F.sec C}
    (h : F.map q x = F.map q y) (h' : F.map q' x = F.map q' y) : x = y := by
  subst e
  apply (hF.glue _ _).1
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · apply (toImg_bij hF f hf (stdSimplex d)).1
    refine (comp1 hF _ _ q (fun x => (hq x).symm) x).trans (h.trans ?_)
    exact (comp1 hF _ _ q (fun x => (hq x).symm) y).symm
  · apply (toImg_bij hF g hg (stdSimplex d')).1
    refine (comp1 hF _ _ q' (fun x => (hq' x).symm) x).trans (h'.trans ?_)
    exact (comp1 hF _ _ q' (fun x => (hq' x).symm) y).symm

theorem glue_ex {n : Nat} {A B : SimplicialComplex n} (a : F.sec A) (b : F.sec B)
    (h : F.map (interLeft A B) a = F.map (interRight A B) b) :
    ∃ s : F.sec (union A B), F.map (unionInl A B) s = a ∧ F.map (unionInr A B) s = b := by
  obtain ⟨s, hs⟩ := (hF.glue A B).2 ⟨(a, b), h⟩
  exact ⟨s, congrArg (fun p => p.1.1) hs, congrArg (fun p => p.1.2) hs⟩

theorem pt_unique (a b : F.sec (stdSimplex 0)) : a = b := hF.point_unique.2 a b

theorem point_subsingleton {n : Nat} {C : SimplicialComplex n} {v : Fin n}
    {hf : StrictF (fun _ : Fin (0 + 1) => v)} (e : C = img (fun _ : Fin (0 + 1) => v) hf (stdSimplex 0))
    (a b : F.sec C) : a = b := by
  subst e
  exact (toImg_bij hF _ hf (stdSimplex 0)).1 (pt_unique hF _ _)

/-- Sections of a triangle are pairs of sections of the two edges at `k`. -/
theorem pair (k : Fin (2 + 1)) (e e' : SimplicialMap (stdSimplex 1) (stdSimplex 2)) (he : StrictF e.toFun)
    (he' : StrictF e'.toFun)
    (hu : union (img e.toFun he (stdSimplex 1)) (img e'.toFun he' (stdSimplex 1)) = horn 2 k)
    (hf : StrictF (fun _ : Fin (0 + 1) => k))
    (hi : inter (img e.toFun he (stdSimplex 1)) (img e'.toFun he' (stdSimplex 1)) =
      img (fun _ : Fin (0 + 1) => k) hf (stdSimplex 0)) :
    (∀ a b, ∃ σ, F.map e σ = a ∧ F.map e' σ = b) ∧
      ∀ σ τ, F.map e σ = F.map e τ → F.map e' σ = F.map e' τ → σ = τ := by
  have hsub : ∀ s, (union (img e.toFun he (stdSimplex 1)) (img e'.toFun he' (stdSimplex 1))).mem s = true →
      (stdSimplex 2).mem s = true := by
    intro s hs
    have hv := (union _ _).valid s hs
    exact std_mem hv.1 hv.2
  have hb : Function.Bijective (F.map (subIncl _ (stdSimplex 2) hsub)) :=
    sub_congr' hu hsub (fun s h => std_mem (horn_iff.1 h).1 (horn_iff.1 h).2.1)
      (hF.collapse_bij 2 (Nat.le_refl 2) k)
  constructor
  · intro a b
    obtain ⟨a', ha⟩ := (toImg_bij hF _ he (stdSimplex 1)).2 a
    obtain ⟨b', hb'⟩ := (toImg_bij hF _ he' (stdSimplex 1)).2 b
    obtain ⟨u, h1, h2⟩ := glue_ex hF a' b' (point_subsingleton hF hi _ _)
    obtain ⟨σ, hσ⟩ := hb.2 u
    refine ⟨σ, ?_, ?_⟩
    · rw [← ha, ← h1, ← hσ]
      simp only [← hF.map_comp]
      exact hF.map_congr _ _ (fun _ _ => rfl) _
    · rw [← hb', ← h2, ← hσ]
      simp only [← hF.map_comp]
      exact hF.map_congr _ _ (fun _ _ => rfl) _
  · intro σ τ h h'
    apply hb.1
    refine two_inj hF rfl (SimplicialMap.comp (unionInl _ _) (toImg e.toFun he (stdSimplex 1)))
      (SimplicialMap.comp (unionInr _ _) (toImg e'.toFun he' (stdSimplex 1))) (fun _ => rfl) (fun _ => rfl)
      ?_ ?_
    · refine (comp1 hF _ _ e (fun _ => rfl) σ).trans (h.trans (comp1 hF _ _ e (fun _ => rfl) τ).symm)
    · refine (comp1 hF _ _ e' (fun _ => rfl) σ).trans (h'.trans (comp1 hF _ _ e' (fun _ => rfl) τ).symm)

end

theorem strict_dec {m n : Nat} (f : Fin m → Fin n) (h : ∀ i j : Fin m, i < j → f i < f j) : StrictF f := h

theorem s01 : StrictF edge01.toFun := strict_dec _ (by decide)
theorem s12 : StrictF edge12.toFun := strict_dec _ (by decide)
theorem s02 : StrictF edge02.toFun := strict_dec _ (by decide)
theorem sp {n : Nat} (v : Fin n) : StrictF (fun _ : Fin (0 + 1) => v) := by
  intro i j h; omega

theorem hu1 : union (img edge01.toFun s01 (stdSimplex 1)) (img edge12.toFun s12 (stdSimplex 1)) =
    horn 2 ⟨1, by omega⟩ := by
  apply complex_test
  simp only [union_iff, img_std]
  decide

theorem hi1 : inter (img edge01.toFun s01 (stdSimplex 1)) (img edge12.toFun s12 (stdSimplex 1)) =
    img (fun _ : Fin (0 + 1) => (⟨1, by omega⟩ : Fin (2 + 1))) (sp _) (stdSimplex 0) := by
  apply complex_test
  simp only [inter_iff, img_std]
  decide

theorem hu2 : union (img edge02.toFun s02 (stdSimplex 1)) (img edge12.toFun s12 (stdSimplex 1)) =
    horn 2 ⟨2, by omega⟩ := by
  apply complex_test
  simp only [union_iff, img_std]
  decide

theorem hi2 : inter (img edge02.toFun s02 (stdSimplex 1)) (img edge12.toFun s12 (stdSimplex 1)) =
    img (fun _ : Fin (0 + 1) => (⟨2, by omega⟩ : Fin (2 + 1))) (sp _) (stdSimplex 0) := by
  apply complex_test
  simp only [inter_iff, img_std]
  decide

def smap {m d : Nat} (f : Fin (m + 1) → Fin (d + 1))
    (hm : ∀ i j : Fin (m + 1), i.val ≤ j.val → (f i).val ≤ (f j).val) :
    SimplicialMap (stdSimplex m) (stdSimplex d) :=
  mk f hm (List.finRange (d + 1)) (std_mem (by
    intro e
    have := List.mem_finRange (⟨0, Nat.succ_pos d⟩ : Fin (d + 1))
    rw [e] at this
    cases this) (sorted_finRange _)) (fun i => List.mem_finRange _)

def duo {n : Nat} (a b : Fin n) : Fin (1 + 1) → Fin n := fun i => if i.val = 0 then a else b
def tri {n : Nat} (a b c : Fin n) : Fin (2 + 1) → Fin n := fun i =>
  if i.val = 0 then a else if i.val = 1 then b else c

theorem fin2 {P : Fin (1 + 1) → Prop} (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) : ∀ x, P x := by
  intro x
  rcases Nat.lt_or_ge x.val 1 with h | h
  · have : x = ⟨0, by omega⟩ := Fin.ext (by show x.val = 0; omega)
    rw [this]; exact h0
  · have : x = ⟨1, by omega⟩ := Fin.ext (by show x.val = 1; have := x.isLt; omega)
    rw [this]; exact h1

/-- faces of the tetrahedron -/
def f012 : SimplicialMap (stdSimplex 2) (stdSimplex 3) := smap (fun i => ⟨i.val, by omega⟩) (fun _ _ h => h)
def f123 : SimplicialMap (stdSimplex 2) (stdSimplex 3) :=
  smap (fun i => ⟨i.val + 1, by omega⟩) (fun _ _ h => Nat.add_le_add_right h 1)
def f013 : SimplicialMap (stdSimplex 2) (stdSimplex 3) := smap (tri 0 1 3) (by decide)
def f023 : SimplicialMap (stdSimplex 2) (stdSimplex 3) := smap (tri 0 2 3) (by decide)
/-- edges of the tetrahedron -/
def g01 : Fin (1 + 1) → Fin (3 + 1) := duo 0 1
def g12 : Fin (1 + 1) → Fin (3 + 1) := duo 1 2
def g13 : Fin (1 + 1) → Fin (3 + 1) := duo 1 3

theorem t012 : StrictF f012.toFun := strict_dec _ (by decide)
theorem t123 : StrictF f123.toFun := strict_dec _ (by decide)
theorem t013 : StrictF f013.toFun := strict_dec _ (by decide)
theorem u01 : StrictF g01 := strict_dec _ (by decide)
theorem u12 : StrictF g12 := strict_dec _ (by decide)
theorem u13 : StrictF g13 := strict_dec _ (by decide)

noncomputable abbrev I012 := img f012.toFun t012 (stdSimplex 2)
noncomputable abbrev I123 := img f123.toFun t123 (stdSimplex 2)
noncomputable abbrev I013 := img f013.toFun t013 (stdSimplex 2)

theorem hA : inter I012 I123 = img g12 u12 (stdSimplex 1) := by
  apply complex_test
  simp only [inter_iff, img_std]
  decide

def inImg {a b : Nat} (g : Fin a → Fin b) (s : List (Fin b)) : Prop :=
  s ≠ [] ∧ strictlySorted s = true ∧ ∀ x, x ∈ s → x ∈ (List.finRange a).map g

instance decInImg {a b : Nat} (g : Fin a → Fin b) (s : List (Fin b)) : Decidable (inImg g s) :=
  inferInstanceAs (Decidable (s ≠ [] ∧ strictlySorted s = true ∧
    ∀ x, x ∈ s → x ∈ (List.finRange a).map g))

theorem img_std' {d n : Nat} {f : Fin (d + 1) → Fin n} {hf : StrictF f} {s : List (Fin n)} :
    (img f hf (stdSimplex d)).mem s = true ↔ inImg f s := img_std

theorem hB : inter (union I012 I123) I013 =
    union (img g01 u01 (stdSimplex 1)) (img g13 u13 (stdSimplex 1)) := by
  apply complex_test
  simp only [inter_iff, union_iff, img_std']
  decide

theorem hC : union (union I012 I123) I013 = horn 3 ⟨1, by omega⟩ := by
  apply complex_test
  simp only [union_iff, img_std]
  decide

section
variable {F : SimplicialData} (hF : IsGroupSheaf F)
include hF

theorem assoc_faces (σ1 σ2 σ3 : F.sec (stdSimplex 2)) (h12 : F.map edge12 σ1 = F.map edge01 σ2)
    (h13 : F.map edge01 σ1 = F.map edge01 σ3) (h23 : F.map edge02 σ2 = F.map edge12 σ3) :
    ∃ ρ : F.sec (stdSimplex 2), F.map edge01 ρ = F.map edge02 σ1 ∧ F.map edge12 ρ = F.map edge12 σ2 ∧
      F.map edge02 ρ = F.map edge02 σ3 := by
  obtain ⟨a1, h1⟩ := (toImg_bij hF _ t012 (stdSimplex 2)).2 σ1
  obtain ⟨a2, h2⟩ := (toImg_bij hF _ t123 (stdSimplex 2)).2 σ2
  obtain ⟨a3, h3⟩ := (toImg_bij hF _ t013 (stdSimplex 2)).2 σ3
  have mA : (inter I012 I123).mem [1, 2] = true := by rw [hA, img_std]; decide
  have m01 : (inter (union I012 I123) I013).mem [0, 1] = true := by
    rw [hB, union_iff, img_std, img_std]; decide
  have m13 : (inter (union I012 I123) I013).mem [1, 3] = true := by
    rw [hB, union_iff, img_std, img_std]; decide
  let qA : SimplicialMap (stdSimplex 1) (inter I012 I123) := mk g12 (by decide) _ mA (by decide)
  let q01 : SimplicialMap (stdSimplex 1) (inter (union I012 I123) I013) := mk g01 (by decide) _ m01 (by decide)
  let q13 : SimplicialMap (stdSimplex 1) (inter (union I012 I123) I013) := mk g13 (by decide) _ m13 (by decide)
  obtain ⟨u, hu1, hu2⟩ := glue_ex hF a1 a2 (by
    apply (img_bij hF hA qA (fun _ => rfl)).1
    refine (comp2 hF (interLeft _ _) qA (toImg _ t012 (stdSimplex 2)) edge12 (fin2 rfl rfl) a1).trans ?_
    refine Eq.trans ?_
      (comp2 hF (interRight _ _) qA (toImg _ t123 (stdSimplex 2)) edge01 (fin2 rfl rfl) a2).symm
    rw [h1, h2, h12])
  obtain ⟨w, hw1, hw2⟩ := glue_ex hF u a3 (by
    refine two_inj hF hB q01 q13 (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · refine Eq.trans ?_
        (comp2 hF (interRight _ _) q01 (toImg _ t013 (stdSimplex 2)) edge01 (fin2 rfl rfl) a3).symm
      rw [h3, ← h13, ← h1, ← hu1]
      simp only [← hF.map_comp]
      refine hF.map_congr _ _ ?_ _
      exact fin2 (fun _ => rfl) (fun _ => rfl)
    · refine Eq.trans ?_
        (comp2 hF (interRight _ _) q13 (toImg _ t013 (stdSimplex 2)) edge12 (fin2 rfl rfl) a3).symm
      rw [h3, ← h23, ← h2, ← hu2]
      simp only [← hF.map_comp]
      refine hF.map_congr _ _ ?_ _
      exact fin2 (fun _ => rfl) (fun _ => rfl))
  have hsub : ∀ s, (union (union I012 I123) I013).mem s = true → (stdSimplex 3).mem s = true := by
    intro s hs
    have hv := (union _ _).valid s hs
    exact std_mem hv.1 hv.2
  have hb : Function.Bijective (F.map (subIncl _ (stdSimplex 3) hsub)) :=
    sub_congr' hC hsub (fun s h => std_mem (horn_iff.1 h).1 (horn_iff.1 h).2.1)
      (hF.collapse_bij 3 (by omega) _)
  obtain ⟨τ, hτ⟩ := hb.2 w
  refine ⟨F.map f023 τ, ?_, ?_, ?_⟩
  · rw [← h1, ← hu1, ← hw1, ← hτ]
    simp only [← hF.map_comp]
    refine hF.map_congr _ _ ?_ _
    exact fin2 (fun _ => rfl) (fun _ => rfl)
  · rw [← h2, ← hu2, ← hw1, ← hτ]
    simp only [← hF.map_comp]
    refine hF.map_congr _ _ ?_ _
    exact fin2 (fun _ => rfl) (fun _ => rfl)
  · rw [← h3, ← hw2, ← hτ]
    simp only [← hF.map_comp]
    refine hF.map_congr _ _ ?_ _
    exact fin2 (fun _ => rfl) (fun _ => rfl)

end

/-! ### the group -/

noncomputable def gmul {F : SimplicialData} (hF : IsGroupSheaf F) (a b : F.sec (stdSimplex 1)) :
    F.sec (stdSimplex 1) :=
  F.map edge02 (Classical.choose ((pair hF _ edge01 edge12 s01 s12 hu1 (sp _) hi1).1 a b))

theorem gmul_law {F : SimplicialData} (hF : IsGroupSheaf F) (σ : F.sec (stdSimplex 2)) :
    F.map edge02 σ = gmul hF (F.map edge01 σ) (F.map edge12 σ) := by
  have hs := Classical.choose_spec
    ((pair hF _ edge01 edge12 s01 s12 hu1 (sp _) hi1).1 (F.map edge01 σ) (F.map edge12 σ))
  exact congrArg (F.map edge02)
    ((pair hF _ edge01 edge12 s01 s12 hu1 (sp _) hi1).2 _ _ hs.1.symm hs.2.symm)

noncomputable def gp0 {F : SimplicialData} (hF : IsGroupSheaf F) : F.sec (stdSimplex 0) :=
  Classical.choice hF.point_unique.1

noncomputable def gone {F : SimplicialData} (hF : IsGroupSheaf F) : F.sec (stdSimplex 1) :=
  F.map constToPoint (gp0 hF)

theorem const_one {F : SimplicialData} (hF : IsGroupSheaf F) {n : Nat} {K : SimplicialComplex n}
    (v : Fin n) (hv : K.mem [v] = true) (q : SimplicialMap (stdSimplex 1) K) (hq : ∀ x, q.toFun x = v)
    (s : F.sec K) : F.map q s = gone hF := by
  have h1 := comp1 hF (mk (fun _ : Fin (0 + 1) => v) (fun _ _ _ => Nat.le_refl _) [v] hv
    (fun _ => List.mem_cons_self ..)) constToPoint q (fun x => (hq x).symm) s
  rw [← h1, pt_unique hF (F.map _ s) (gp0 hF)]
  rfl

def d001 : SimplicialMap (stdSimplex 2) (stdSimplex 1) := smap (tri 0 0 1) (by decide)

theorem gone_mul {F : SimplicialData} (hF : IsGroupSheaf F) (a : F.sec (stdSimplex 1)) :
    gmul hF (gone hF) a = a := by
  have h := gmul_law hF (F.map d001 a)
  have h1 : F.map edge01 (F.map d001 a) = gone hF := by
    rw [← hF.map_comp]
    exact const_one hF 0 (by decide) _ (by decide) a
  have h2 : F.map edge12 (F.map d001 a) = a :=
    (comp1 hF d001 edge12 (SimplicialMap.id _) (fin2 rfl rfl) a).trans (hF.map_id a)
  have h3 : F.map edge02 (F.map d001 a) = a :=
    (comp1 hF d001 edge02 (SimplicialMap.id _) (fin2 rfl rfl) a).trans (hF.map_id a)
  rw [h1, h2, h3] at h
  exact h.symm

theorem gmul_assoc {F : SimplicialData} (hF : IsGroupSheaf F) (a b c : F.sec (stdSimplex 1)) :
    gmul hF (gmul hF a b) c = gmul hF a (gmul hF b c) := by
  have P := (pair hF _ edge01 edge12 s01 s12 hu1 (sp _) hi1).1
  obtain ⟨σ1, h1, h1'⟩ := P a b
  obtain ⟨σ2, h2, h2'⟩ := P b c
  obtain ⟨σ3, h3, h3'⟩ := P a (gmul hF b c)
  have e1 := gmul_law hF σ1
  have e2 := gmul_law hF σ2
  have e3 := gmul_law hF σ3
  rw [h1, h1'] at e1
  rw [h2, h2'] at e2
  rw [h3, h3'] at e3
  obtain ⟨ρ, r1, r2, r3⟩ := assoc_faces hF σ1 σ2 σ3 (h1'.trans h2.symm) (h1.trans h3.symm) (e2.trans h3'.symm)
  have e4 := gmul_law hF ρ
  rw [r1, r2, r3, e1, h2', e3] at e4
  exact e4.symm

theorem gleft_inv {F : SimplicialData} (hF : IsGroupSheaf F) (a : F.sec (stdSimplex 1)) :
    ∃ b, gmul hF b a = gone hF := by
  obtain ⟨σ, h1, h2⟩ := (pair hF _ edge02 edge12 s02 s12 hu2 (sp _) hi2).1 (gone hF) a
  refine ⟨F.map edge01 σ, ?_⟩
  have h := gmul_law hF σ
  rw [h1, h2] at h
  exact h.symm

/-- The group of sections on the interval. -/
noncomputable abbrev grp {F : SimplicialData} (hF : IsGroupSheaf F) : Group (F.sec (stdSimplex 1)) :=
  @Group.ofLeftAxioms (F.sec (stdSimplex 1)) ⟨gmul hF⟩ ⟨fun a => Classical.choose (gleft_inv hF a)⟩ ⟨gone hF⟩
    (gmul_assoc hF) (gone_mul hF) (fun a => Classical.choose_spec (gleft_inv hF a))

/-! ### edges and triangles of a complex -/

theorem duo_mono {n : Nat} {u v : Fin n} (h : u.val ≤ v.val) :
    ∀ i j : Fin (1 + 1), i.val ≤ j.val → (duo u v i).val ≤ (duo u v j).val := by
  intro i j hij
  simp only [duo]
  by_cases h1 : i.val = 0
  · by_cases h2 : j.val = 0
    · rw [if_pos h1, if_pos h2] <;> exact Nat.le_refl _
    · rw [if_pos h1, if_neg h2]; exact h
  · rw [if_neg h1, if_neg (by omega)] <;> exact Nat.le_refl _

theorem duo_mem {n : Nat} {u v : Fin n} : ∀ i, duo u v i ∈ [u, v] := fin2 (by simp [duo]) (by simp [duo])

def em {n : Nat} {K : SimplicialComplex n} (u v : Fin n) (h : u.val < v.val) (m : K.mem [u, v] = true) :
    SimplicialMap (stdSimplex 1) K := mk (duo u v) (duo_mono (Nat.le_of_lt h)) [u, v] m duo_mem

theorem tri_mono {n : Nat} {u v w : Fin n} (h : u.val ≤ v.val) (h' : v.val ≤ w.val) :
    ∀ i j : Fin (2 + 1), i.val ≤ j.val → (tri u v w i).val ≤ (tri u v w j).val := by
  intro i j hij
  simp only [tri]
  by_cases h1 : i.val = 0
  · rw [if_pos h1]
    by_cases h2 : j.val = 0
    · rw [if_pos h2] <;> exact Nat.le_refl _
    · rw [if_neg h2]
      by_cases h3 : j.val = 1
      · rw [if_pos h3]; exact h
      · rw [if_neg h3]; omega
  · rw [if_neg h1, if_neg (show ¬ j.val = 0 by omega)]
    by_cases h2 : i.val = 1
    · rw [if_pos h2]
      by_cases h3 : j.val = 1
      · rw [if_pos h3] <;> exact Nat.le_refl _
      · rw [if_neg h3]; exact h'
    · rw [if_neg h2, if_neg (show ¬ j.val = 1 by omega)] <;> exact Nat.le_refl _

theorem tri_mem {n : Nat} {u v w : Fin n} (i) : tri u v w i ∈ [u, v, w] := by
  simp only [tri]
  split
  · simp
  · split <;> simp

def tm {n : Nat} {K : SimplicialComplex n} (u v w : Fin n) (h : u.val < v.val) (h' : v.val < w.val)
    (m : K.mem [u, v, w] = true) : SimplicialMap (stdSimplex 2) K :=
  mk (tri u v w) (tri_mono (Nat.le_of_lt h) (Nat.le_of_lt h')) [u, v, w] m tri_mem

section
variable {F : SimplicialData} (hF : IsGroupSheaf F)

/-- The cocycle of values of a section on the edges. -/
noncomputable def eta {n : Nat} (K : SimplicialComplex n) (s : F.sec K) :
    @Cocycle (F.sec (stdSimplex 1)) (grp hF) n K :=
  letI := grp hF
  { val := fun u v h m => F.map (em u v h m) s
    cocycle := by
      intro u v w huv hvw hT
      have h := gmul_law hF (F.map (tm u v w huv hvw hT) s)
      refine Eq.trans (Eq.symm ?_) (Eq.trans h.symm ?_)
      · show gmul hF _ _ = gmul hF _ _
        rw [comp1 hF (tm u v w huv hvw hT) edge01 (em u v huv _) (fin2 rfl rfl),
          comp1 hF (tm u v w huv hvw hT) edge12 (em v w hvw _) (fin2 rfl rfl)]
      · exact comp1 hF (tm u v w huv hvw hT) edge02 (em u w (Nat.lt_trans huv hvw) _) (fin2 rfl rfl) s }

theorem eta_natural {n m : Nat} {K : SimplicialComplex n} {L : SimplicialComplex m}
    (f : SimplicialMap K L) (s : F.sec L) :
    eta hF K (F.map f s) = @cocyclePullback _ (grp hF) _ _ _ _ f (eta hF L s) := by
  letI := grp hF
  apply cext
  intro u v h hm
  by_cases h1 : (f.toFun u).val < (f.toFun v).val
  · refine Eq.trans ?_ (pb_pos f (eta hF L s) h hm h1 (map_edge f hm h1)).symm
    exact comp1 hF f (em u v h hm) (em _ _ h1 (map_edge f hm h1)) (fin2 rfl rfl) s
  · refine Eq.trans ?_ (pb_neg f (eta hF L s) h hm h1).symm
    have e : f.toFun v = f.toFun u :=
      Fin.ext (Nat.le_antisymm (Nat.not_lt.1 h1) (f.mono _ _ (Nat.le_of_lt h)))
    show F.map (em u v h hm) (F.map f s) = gone hF
    rw [← hF.map_comp]
    refine const_one hF (f.toFun u) ?_ _ (fin2 rfl e) s
    have := f.map_mem [u] (mem_left hm)
    exact this

/-! ### the comparison is bijective, by induction on the number of simplices -/

theorem eta_union {n : Nat} {L I : SimplicialComplex n} (hL : Function.Bijective (eta hF L))
    (hI : Function.Bijective (eta hF I)) (hJ : Function.Injective (eta hF (inter L I))) :
    Function.Bijective (eta hF (union L I)) := by
  letI := grp hF
  constructor
  · intro s t hst
    apply (hF.glue L I).1
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · apply hL.1
      show eta hF L (F.map (unionInl L I) s) = eta hF L (F.map (unionInl L I) t)
      rw [eta_natural, eta_natural, hst]
    · apply hI.1
      show eta hF I (F.map (unionInr L I) s) = eta hF I (F.map (unionInr L I) t)
      rw [eta_natural, eta_natural, hst]
  · intro c
    obtain ⟨a, ha⟩ := hL.2 (cocyclePullback (unionInl L I) c)
    obtain ⟨b, hb⟩ := hI.2 (cocyclePullback (unionInr L I) c)
    obtain ⟨s, h1, h2⟩ := glue_ex hF a b (by
      apply hJ
      rw [eta_natural, eta_natural, ha, hb]
      exact comp2 (nerve_sheaf _) (unionInl L I) (interLeft L I) (unionInr L I) (interRight L I)
        (fun _ => rfl) c)
    refine ⟨s, ?_⟩
    apply ((nerve_sheaf (F.sec (stdSimplex 1))).glue L I).1
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · show cocyclePullback (unionInl L I) (eta hF _ s) = cocyclePullback (unionInl L I) c
      rw [← eta_natural, h1, ha]
    · show cocyclePullback (unionInr L I) (eta hF _ s) = cocyclePullback (unionInr L I) c
      rw [← eta_natural, h2, hb]

theorem eta_square {n m : Nat} {K : SimplicialComplex n} {L : SimplicialComplex m} (f : SimplicialMap K L)
    (hf : Function.Bijective (F.map f))
    (hg : Function.Bijective (@cocyclePullback _ (grp hF) _ _ _ _ f)) (hK : Function.Bijective (eta hF K)) :
    Function.Bijective (eta hF L) :=
  bij_square (a := F.map f) (b := eta hF K) (x := eta hF L) (c := @cocyclePullback _ (grp hF) _ _ _ _ f)
    (fun s => (eta_natural hF f s).symm) hf hK hg

theorem eta_std0 : Function.Bijective (eta hF (stdSimplex 0)) := by
  letI := grp hF
  constructor
  · intro a b _; exact pt_unique hF a b
  · intro c
    exact ⟨gp0 hF, ((nerve_sheaf (F.sec (stdSimplex 1))).point_unique).2 _ c⟩

theorem eta_std1 : Function.Bijective (eta hF (stdSimplex 1)) := by
  letI := grp hF
  have m0 : (stdSimplex 1).mem [(⟨0, by omega⟩ : Fin (1 + 1)), ⟨1, by omega⟩] = true := by decide
  have h1 : ∀ s, (eta hF (stdSimplex 1) s).val ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one m0 = s := by
    intro s
    show F.map (em _ _ _ m0) s = s
    exact (hF.map_congr (em _ _ _ m0) (SimplicialMap.id _) (fin2 (fun _ => rfl) (fun _ => rfl)) s).trans
      (hF.map_id s)
  constructor
  · intro a b h
    rw [← h1 a, ← h1 b, h]
  · intro c
    refine ⟨c.val ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one m0, ?_⟩
    apply (part1 (F.sec (stdSimplex 1))).2.1.1
    exact h1 _

def cnt {n : Nat} (K : SimplicialComplex n) : Nat := (subs (List.finRange n)).countP K.mem

theorem countP_lt {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x, p x = true → q x = true) →
    ∀ {a}, a ∈ l → p a = false → q a = true → l.countP p < l.countP q := by
  intro l
  induction l with
  | nil => intro _ a ha; cases ha
  | cons b r ih =>
    intro h a ha hp hq
    have hle : r.countP p ≤ r.countP q := List.countP_mono_left (fun x _ hx => h x hx)
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.1 ha with e | e
    · subst e
      rw [hp, hq]
      simp
      omega
    · have := ih h e hp hq
      by_cases h1 : p b = true
      · rw [if_pos h1, if_pos (h b h1)]; omega
      · rw [if_neg h1]; omega

theorem cnt_lt {n : Nat} {K L : SimplicialComplex n} (h : ∀ s, L.mem s = true → K.mem s = true)
    {s : List (Fin n)} (hs : K.mem s = true) (hs' : L.mem s = false) : cnt L < cnt K :=
  countP_lt h (mem_subs (sorted_finRange n) (K.valid s hs).2 (fun x _ => List.mem_finRange x)) hs' hs

/-- Remove a simplex of maximal length. -/
def del {n : Nat} (K : SimplicialComplex n) (s : List (Fin n)) (hs : strictlySorted s = true)
    (hmax : ∀ t, K.mem t = true → t.length ≤ s.length) : SimplicialComplex n where
  mem := fun t => K.mem t && !decide (t = s)
  valid := fun t h => by
    simp only [Bool.and_eq_true] at h
    exact K.valid t h.1
  downward := fun t t' h hne ht hsub => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    refine ⟨K.downward t t' h.1 hne ht hsub, fun e => ?_⟩
    subst e
    exact h.2 (sorted_eq_of_len ht (K.valid t' h.1).2 hsub (hmax t' h.1)).symm

theorem del_iff {n : Nat} {K : SimplicialComplex n} {s : List (Fin n)} {hs hmax} {t : List (Fin n)} :
    (del K s hs hmax).mem t = true ↔ K.mem t = true ∧ t ≠ s := by
  simp [del]

/-- The strictly increasing enumeration of a sorted list. -/
theorem enum {n d : Nat} {s : List (Fin n)} (hs : strictlySorted s = true) (hl : s.length = d + 1) :
    ∃ f : Fin (d + 1) → Fin n, StrictF f ∧ (List.finRange (d + 1)).map f = s := by
  refine ⟨fun i => s.get ⟨i.val, by rw [hl]; exact i.isLt⟩, ?_, ?_⟩
  · intro i j hij
    exact List.pairwise_iff_getElem.1 (pairwise_of_sorted hs) i.val j.val _ _ hij
  · apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp

theorem exists_top {n : Nat} (K : SimplicialComplex n) (h : ∃ s, K.mem s = true) :
    ∃ s, K.mem s = true ∧ ∀ t, K.mem t = true → t.length ≤ s.length := by
  have hb : ∀ s, K.mem s = true → s.length ≤ n := by
    intro s hs
    have := sorted_len (K.valid s hs).2 (sorted_finRange n) (fun x _ => List.mem_finRange x)
    simpa using this
  have key : ∀ k s, K.mem s = true → n ≤ s.length + k →
      ∃ s, K.mem s = true ∧ ∀ t, K.mem t = true → t.length ≤ s.length := by
    intro k
    induction k with
    | zero => intro s hs hk; exact ⟨s, hs, fun t ht => by have := hb t ht; omega⟩
    | succ k ih =>
      intro s hs hk
      by_cases h : ∃ t, K.mem t = true ∧ s.length < t.length
      · obtain ⟨t, ht, hst⟩ := h
        exact ih t ht (by omega)
      · exact ⟨s, hs, fun t ht => Nat.not_lt.1 fun h' => h ⟨t, ht, h'⟩⟩
  obtain ⟨s, hs⟩ := h
  exact key n s hs (by omega)

theorem eta_img {d n : Nat} {f : Fin (d + 1) → Fin n} (hf : StrictF f)
    (h : Function.Bijective (eta hF (stdSimplex d))) : Function.Bijective (eta hF (img f hf (stdSimplex d))) :=
  letI := grp hF
  eta_square hF (toImg f hf (stdSimplex d)) (toImg_bij hF f hf _)
    (toImg_bij (nerve_sheaf (F.sec (stdSimplex 1))) f hf _) h

theorem eta_bij : ∀ (N n : Nat) (K : SimplicialComplex n), cnt K ≤ N → Function.Bijective (eta hF K) := by
  letI := grp hF
  intro N
  induction N with
  | zero =>
    intro n K hK
    exact eta_aux K (fun L h s hs hs' => absurd (cnt_lt h hs hs') (by omega))
  | succ N ih =>
    intro n K hK
    exact eta_aux K (fun L h s hs hs' => ih n L (by have := cnt_lt h hs hs'; omega))
where
  eta_aux {n : Nat} (K : SimplicialComplex n)
      (IH : ∀ L : SimplicialComplex n, (∀ s, L.mem s = true → K.mem s = true) → ∀ s, K.mem s = true →
        L.mem s = false → Function.Bijective (eta hF L)) : Function.Bijective (eta hF K) := by
    letI := grp hF
    by_cases hne : ∃ s, K.mem s = true
    · obtain ⟨s, hs, hmax⟩ := exists_top K hne
      have hv := K.valid s hs
      obtain ⟨d, hd⟩ : ∃ d, s.length = d + 1 := by
        cases s with
        | nil => exact absurd rfl hv.1
        | cons a r => exact ⟨r.length, rfl⟩
      obtain ⟨f, hf, hfs⟩ := enum hv.2 hd
      have hI : ∀ t, (img f hf (stdSimplex d)).mem t = true ↔
          t ≠ [] ∧ strictlySorted t = true ∧ ∀ x, x ∈ t → x ∈ s := by
        intro t
        rw [img_std, hfs]
      have hIK : ∀ t, (img f hf (stdSimplex d)).mem t = true → K.mem t = true := by
        intro t ht
        have h := (hI t).1 ht
        exact K.downward t s hs h.1 h.2.1 h.2.2
      by_cases hall : ∀ t, K.mem t = true → (img f hf (stdSimplex d)).mem t = true
      · have e : K = img f hf (stdSimplex d) := complex_ext fun t => ⟨hall t, hIK t⟩
        rcases Nat.lt_or_ge d 2 with h2 | h2
        · subst e
          apply eta_img
          match d, h2 with
          | 0, _ => exact eta_std0 hF
          | 1, _ => exact eta_std1 hF
        · let k : Fin (d + 1) := ⟨0, Nat.succ_pos d⟩
          have hJK : ∀ t, (img f hf (horn d k)).mem t = true → K.mem t = true := by
            intro t ht
            obtain ⟨z, hz, rfl⟩ := img_iff.1 ht
            exact hIK _ (img_iff.2 ⟨z, std_mem (horn_iff.1 hz).1 (horn_iff.1 hz).2.1, rfl⟩)
          let g : SimplicialMap (stdSimplex d) K :=
            mk f (fun _ _ h => hf.le h) s hs (fun i => by
              rw [← hfs]; exact List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
          have hcol : IsElementaryCollapse d k K (img f hf (horn d k)) g := by
            refine ⟨hJK, hf, ?_, ?_⟩
            · intro t
              constructor
              · intro ht; exact Or.inr (img_iff.1 (hall t ht))
              · rintro (ht | ht)
                · exact hJK t ht
                · exact hIK t (img_iff.2 ht)
            · intro t
              constructor
              · rintro ⟨ht, _⟩; exact img_iff.1 ht
              · rintro ⟨z, hz, rfl⟩
                exact ⟨img_iff.2 ⟨z, hz, rfl⟩, z, std_mem (horn_iff.1 hz).1 (horn_iff.1 hz).2.1, rfl⟩
          refine eta_square hF (subIncl (img f hf (horn d k)) K hJK) (collapse hF h2 k K _ g hcol)
            (collapse (nerve_sheaf (F.sec (stdSimplex 1))) h2 k K _ g hcol) ?_
          refine IH _ hJK s hs ?_
          rw [Bool.eq_false_iff]
          intro h
          obtain ⟨z, hz, e'⟩ := img_iff.1 h
          have h3 := (horn_iff.1 hz).2.2.1
          have h4 := congrArg List.length e'
          rw [List.length_map, hd] at h4
          exact h3 h4
      · obtain ⟨t, ht, ht'⟩ : ∃ t, K.mem t = true ∧ (img f hf (stdSimplex d)).mem t = false := by
          refine Classical.byContradiction fun h => hall fun t ht => ?_
          cases h1 : (img f hf (stdSimplex d)).mem t with
          | true => rfl
          | false => exact absurd ⟨t, ht, h1⟩ h
        have e : K = union (del K s hv.2 hmax) (img f hf (stdSimplex d)) := by
          apply complex_ext
          intro x
          rw [union_iff, del_iff]
          constructor
          · intro hx
            by_cases h : x = s
            · subst h; exact Or.inr ((hI x).2 ⟨hv.1, hv.2, fun _ h => h⟩)
            · exact Or.inl ⟨hx, h⟩
          · rintro (h | h)
            · exact h.1
            · exact hIK x h
        have hdel : (del K s hv.2 hmax).mem s = false := by
          rw [Bool.eq_false_iff]
          intro h
          exact (del_iff.1 h).2 rfl
        have hU := eta_union hF (L := del K s hv.2 hmax) (I := img f hf (stdSimplex d))
          (IH _ (fun x hx => (del_iff.1 hx).1) s hs hdel) (IH _ hIK t ht ht')
          (IH _ (fun x hx => (del_iff.1 (inter_iff.1 hx).1).1) s hs (by simp [inter, hdel])).1
        rw [← e] at hU
        exact hU
    · have e : K = emptyComplex n := by
        apply complex_ext
        intro s
        constructor
        · intro h; exact absurd ⟨s, h⟩ hne
        · intro h; cases h
      subst e
      constructor
      · intro a b _; exact (hF.empty_unique n).2 a b
      · intro c
        obtain ⟨a⟩ := (hF.empty_unique n).1
        exact ⟨a, ((nerve_sheaf (F.sec (stdSimplex 1))).empty_unique n).2 _ c⟩

end

theorem part3 (F : SimplicialData) (hF : IsGroupSheaf F) :
    ∃ (inst : Group (F.sec (stdSimplex 1))),
        (∀ (pt : F.sec (stdSimplex 0)),
          @One.one _ inst.toOne = F.map constToPoint pt) ∧
        (∀ (σ : F.sec (stdSimplex 2)),
          F.map edge02 σ = @HMul.hMul _ _ _ (@instHMul _ inst.toMul)
            (F.map edge01 σ) (F.map edge12 σ)) ∧
        (∃ (η : SheafHom F (@nerveData (F.sec (stdSimplex 1)) inst)),
          ∀ {n : Nat} (K : SimplicialComplex n), Function.Bijective (η.app K)) := by
  refine ⟨grp hF, ?_, gmul_law hF, ⟨⟨fun K s => eta hF K s, fun f s => eta_natural hF f s⟩, ?_⟩⟩
  · intro pt
    show gone hF = F.map constToPoint pt
    rw [pt_unique hF pt (gp0 hF)]
    rfl
  · intro n K
    exact eta_bij hF (cnt K) n K (Nat.le_refl _)

/-! ### homomorphisms -/

/-- The cocycle on the interval with value `g`. -/
def iv {G : Type} [Group G] (g : G) : Cocycle G (stdSimplex 1) :=
  cob (stdSimplex 1) (fun i => if i.val = 0 then 1 else g)

theorem m01 : (stdSimplex 1).mem [(⟨0, by omega⟩ : Fin (1 + 1)), ⟨1, by omega⟩] = true := by decide

theorem ev_iv {G : Type} [Group G] (g : G) : nerveEdgeEval G (iv g) = g := by
  show ((1 : G))⁻¹ * g = g
  rw [inv_one, one_mul]

theorem iv_ev {G : Type} [Group G] (c : Cocycle G (stdSimplex 1)) : iv (nerveEdgeEval G c) = c :=
  (part1 G).2.1.1 (ev_iv _)

theorem ev_em {G : Type} [Group G] {n : Nat} {K : SimplicialComplex n} (c : Cocycle G K) (u v : Fin n)
    (h : u.val < v.val) (m : K.mem [u, v] = true) :
    nerveEdgeEval G (cocyclePullback (em u v h m) c) = c.val u v h m :=
  pb_pos (em u v h m) c Nat.zero_lt_one m01 h m

section
variable {G H : Type} [Group G] [Group H]

noncomputable def back (η : SheafHom (nerveData G) (nerveData H)) (g : G) : H :=
  nerveEdgeEval H (η.app (stdSimplex 1) (iv g))

theorem back_val (η : SheafHom (nerveData G) (nerveData H)) {n : Nat} {K : SimplicialComplex n}
    (c : Cocycle G K) (u v : Fin n) (h : u.val < v.val) (m : K.mem [u, v] = true) :
    Cocycle.val (η.app K c) u v h m = back η (c.val u v h m) := by
  have h1 := η.natural (em u v h m) c
  have h2 : iv (c.val u v h m) = cocyclePullback (em u v h m) c := by
    rw [← ev_em c u v h m, iv_ev]
  have h3 := ev_em (η.app K c) u v h m
  rw [back, h2, ← h3]
  exact congrArg (nerveEdgeEval H) h1.symm

theorem back_mul (η : SheafHom (nerveData G) (nerveData H)) (a b : G) :
    back η (a * b) = back η a * back η b := by
  let c : Cocycle G (stdSimplex 2) := cob (stdSimplex 2)
    (fun i => if i.val = 0 then 1 else if i.val = 1 then a else a * b)
  have hT : (stdSimplex 2).mem [(⟨0, by omega⟩ : Fin (2 + 1)), ⟨1, by omega⟩, ⟨2, by omega⟩] = true := by decide
  have k01 : (stdSimplex 2).mem [(⟨0, by omega⟩ : Fin (2 + 1)), ⟨1, by omega⟩] = true := by decide
  have k12 : (stdSimplex 2).mem [(⟨1, by omega⟩ : Fin (2 + 1)), ⟨2, by omega⟩] = true := by decide
  have k02 : (stdSimplex 2).mem [(⟨0, by omega⟩ : Fin (2 + 1)), ⟨2, by omega⟩] = true := by decide
  have e01 : c.val ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) k01 = a := by
    show (1 : G)⁻¹ * a = a
    rw [inv_one, one_mul]
  have e12 : c.val ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) k12 = b := by
    show a⁻¹ * (a * b) = b
    rw [inv_mul_cancel_left]
  have e02 : c.val ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) k02 = a * b := by
    show (1 : G)⁻¹ * (a * b) = a * b
    rw [inv_one, one_mul]
  have h := (η.app (stdSimplex 2) c : Cocycle H (stdSimplex 2)).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩
    ⟨2, by omega⟩ (by decide) (by decide) hT
  have h1 := back_val η c ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) k01
  have h2 := back_val η c ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) k12
  have h3 := back_val η c ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) k02
  rw [e01] at h1
  rw [e12] at h2
  rw [e02] at h3
  rw [← h1, ← h2, ← h3]
  exact h.symm

theorem back_one (η : SheafHom (nerveData G) (nerveData H)) : back η 1 = 1 := by
  have h := back_mul η 1 1
  rw [one_mul] at h
  refine mul_left_cancel (a := back η 1) ?_
  rw [← h, mul_one]

theorem shom_ext : ∀ {η θ : SheafHom (nerveData G) (nerveData H)},
    (∀ {n : Nat} (K : SimplicialComplex n) c, η.app K c = θ.app K c) → η = θ := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  have : @a = @b := by
    funext n K c
    exact h K c
  subst this
  rfl

theorem hom_bij : Function.Bijective (homToSheafHom (G := G) (H := H)) := by
  constructor
  · intro φ ψ h
    refine MonoidHom.ext fun g => ?_
    have h1 := congrArg (fun η : SheafHom (nerveData G) (nerveData H) =>
      nerveEdgeEval H (η.app (stdSimplex 1) (iv g))) h
    have h2 : φ (nerveEdgeEval G (iv g)) = ψ (nerveEdgeEval G (iv g)) := h1
    rwa [ev_iv] at h2
  · intro η
    refine ⟨{ toFun := back η, map_one' := back_one η, map_mul' := back_mul η }, ?_⟩
    apply shom_ext
    intro n K c
    apply cext
    intro u v h m
    exact (back_val η c u v h m).symm

end

/-! ### prisms -/

section
variable {G : Type} [Group G]

/-- Value of a cocycle, extended by `1` on degenerate edges. -/
def dval {n : Nat} {K : SimplicialComplex n} (s : Cocycle G K) (u v : Fin n) : G :=
  if h : u.val < v.val then (if m : K.mem [u, v] = true then s.val u v h m else 1) else 1

theorem dval_pos {n : Nat} {K : SimplicialComplex n} (s : Cocycle G K) {u v : Fin n} (h : u.val < v.val)
    (m : K.mem [u, v] = true) : dval s u v = s.val u v h m := by
  simp only [dval]
  rw [dif_pos h, dif_pos m]

theorem dval_self {n : Nat} {K : SimplicialComplex n} (s : Cocycle G K) (u : Fin n) : dval s u u = 1 := by
  simp only [dval]
  rw [dif_neg (Nat.lt_irrefl _)]

def side {n : Nat} (h : Fin n → G) (x : Fin (2 * n)) : G := if x.val < n then 1 else h (prismProj x)

theorem prism_mem {n : Nat} {K : SimplicialComplex n} {s : List (Fin (2 * n))} :
    (prism K).mem s = true ↔ s ≠ [] ∧ strictlySorted s = true ∧ weaklySorted (s.map prismProj) = true ∧
      K.mem (dedupAdj (s.map prismProj)) = true := by
  simp only [prism, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨a, b, c, d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨⟨a, b⟩, c⟩, d⟩

theorem dval_cocycle {n : Nat} {K : SimplicialComplex n} (s : Cocycle G K) (u v w : Fin n)
    (h : weaklySorted [u, v, w] = true) (m : K.mem (dedupAdj [u, v, w]) = true) :
    dval s u v * dval s v w = dval s u w := by
  simp only [weaklySorted, Bool.and_eq_true, decide_eq_true_eq] at h
  by_cases h1 : u = v
  · subst h1
    rw [dval_self, one_mul]
  by_cases h2 : v = w
  · subst h2
    rw [dval_self, mul_one]
  simp only [dedupAdj, if_neg h1, if_neg h2] at m
  have h1' : u.val < v.val := by
    have : u.val ≠ v.val := fun e => h1 (Fin.ext e)
    omega
  have h2' : v.val < w.val := by
    have : v.val ≠ w.val := fun e => h2 (Fin.ext e)
    omega
  have e := s.cocycle u v w h1' h2' m
  have k1 := K.downward [u, v] _ m (by simp) (sorted_two h1')
    (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)
  have k2 := K.downward [v, w] _ m (by simp) (sorted_two h2')
    (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)
  have k3 := K.downward [u, w] _ m (by simp) (sorted_two (Nat.lt_trans h1' h2'))
    (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)
  rw [dval_pos s h1' k1, dval_pos s h2' k2, dval_pos s (Nat.lt_trans h1' h2') k3]
  exact e

/-- The prism between a cocycle and its gauge transform. -/
def gp {n : Nat} {K : SimplicialComplex n} (s : Cocycle G K) (h : Fin n → G) : Cocycle G (prism K) where
  val := fun x y _ _ => (side h x)⁻¹ * (dval s (prismProj x) (prismProj y) * side h y)
  cocycle := fun x y z _ _ hT => by
    have hT' := prism_mem.1 hT
    have e := dval_cocycle s _ _ _ hT'.2.2.1 hT'.2.2.2
    rw [← e, mul_assoc, mul_assoc, mul_inv_cancel_left, mul_assoc]

theorem pj_bot {n : Nat} (u : Fin n) (h : u.val < 2 * n) : prismProj (⟨u.val, h⟩ : Fin (2 * n)) = u := by
  simp only [prismProj]
  rw [dif_pos u.isLt]

theorem pj_top {n : Nat} (u : Fin n) (h : n + u.val < 2 * n) :
    prismProj (⟨n + u.val, h⟩ : Fin (2 * n)) = u := by
  simp only [prismProj]
  rw [dif_neg (by omega)]
  exact Fin.ext (by show n + u.val - n = u.val; omega)

theorem side_bot {n : Nat} (g : Fin n → G) (u : Fin n) (h : u.val < 2 * n) :
    side g (⟨u.val, h⟩ : Fin (2 * n)) = 1 := if_pos u.isLt

theorem side_top {n : Nat} (g : Fin n → G) (u : Fin n) (h : n + u.val < 2 * n) :
    side g (⟨n + u.val, h⟩ : Fin (2 * n)) = g u := by
  refine (if_neg (by show ¬ n + u.val < n; omega)).trans ?_
  rw [pj_top]

theorem prism_iff {n : Nat} (K : SimplicialComplex n) (s t : Cocycle G K) :
    PrismHomotopic s t ↔ GaugeEquivalent s t := by
  constructor
  · rintro ⟨P, hs, ht⟩
    have hvert : ∀ u : Fin n, K.mem [u] = true →
        (prism K).mem [(⟨u.val, by omega⟩ : Fin (2 * n)), ⟨n + u.val, by omega⟩] = true := by
      intro u hu
      refine prism_mem.2 ⟨by simp, sorted_two (by show u.val < n + u.val; have := u.isLt; omega), ?_, ?_⟩
      · simp [weaklySorted, pj_bot, pj_top]
      · simpa [dedupAdj, pj_bot, pj_top] using hu
    refine ⟨fun u => if hu : K.mem [u] = true then
      P.val ⟨u.val, by omega⟩ ⟨n + u.val, by omega⟩ (by show u.val < n + u.val; have := u.isLt; omega)
        (hvert u hu) else 1, ?_⟩
    intro u v huv hm
    have hu := mem_left hm
    have hv := mem_right hm
    have hun := u.isLt
    have hvn := v.isLt
    show t.val u v huv hm = (dite _ _ _)⁻¹ * s.val u v huv hm * (dite _ _ _)
    rw [dif_pos hu, dif_pos hv, mul_assoc]
    have hne : u ≠ v := fun e => Nat.lt_irrefl _ (e ▸ huv)
    have T1 : (prism K).mem [(⟨u.val, by omega⟩ : Fin (2 * n)), ⟨v.val, by omega⟩, ⟨n + v.val, by omega⟩]
        = true := by
      refine prism_mem.2 ⟨by simp, sorted_three huv (by show v.val < n + v.val; omega), ?_, ?_⟩
      · simp [weaklySorted, pj_bot, pj_top, Nat.le_of_lt huv]
      · simpa [dedupAdj, pj_bot, pj_top, hne] using hm
    have T2 : (prism K).mem [(⟨u.val, by omega⟩ : Fin (2 * n)), ⟨n + u.val, by omega⟩, ⟨n + v.val, by omega⟩]
        = true := by
      refine prism_mem.2 ⟨by simp, sorted_three (by show u.val < n + u.val; omega)
        (by show n + u.val < n + v.val; omega), ?_, ?_⟩
      · simp [weaklySorted, pj_bot, pj_top, Nat.le_of_lt huv]
      · simpa [dedupAdj, pj_bot, pj_top, hne] using hm
    have e1 := P.cocycle _ _ _ huv (by show v.val < n + v.val; omega) T1
    have e2 := P.cocycle _ _ _ (by show u.val < n + u.val; omega) (by show n + u.val < n + v.val; omega) T2
    have es := congrArg (fun c : Cocycle G K => c.val u v huv hm) hs
    have et := congrArg (fun c : Cocycle G K => c.val u v huv hm) ht
    have es' := (pb_pos (prismBot K) P huv hm huv (map_edge (prismBot K) hm huv)).symm.trans es
    have h' : ((prismTop K).toFun u).val < ((prismTop K).toFun v).val := Nat.add_lt_add_left huv n
    have et' := (pb_pos (prismTop K) P huv hm h' (map_edge (prismTop K) hm h')).symm.trans et
    refine mul_left_cancel (Eq.trans ?_ (mul_inv_cancel_left _ _).symm)
    refine (congrArg (_ * ·) et'.symm).trans (e2.trans (e1.symm.trans ?_))
    exact congrArg (· * _) es'
  · rintro ⟨h, hst⟩
    refine ⟨gp s h, ?_, ?_⟩
    · apply cext
      intro u v huv hm
      refine (pb_pos (prismBot K) (gp s h) huv hm huv (map_edge (prismBot K) hm huv)).trans ?_
      show (side h ⟨u.val, _⟩)⁻¹ * (dval s (prismProj ⟨u.val, _⟩) (prismProj ⟨v.val, _⟩) * side h ⟨v.val, _⟩) = _
      rw [side_bot, side_bot, pj_bot, pj_bot, inv_one, one_mul, mul_one, dval_pos s huv hm]
    · apply cext
      intro u v huv hm
      have h' : ((prismTop K).toFun u).val < ((prismTop K).toFun v).val := Nat.add_lt_add_left huv n
      refine (pb_pos (prismTop K) (gp s h) huv hm h' (map_edge (prismTop K) hm h')).trans ?_
      show (side h ⟨n + u.val, _⟩)⁻¹ *
        (dval s (prismProj ⟨n + u.val, _⟩) (prismProj ⟨n + v.val, _⟩) * side h ⟨n + v.val, _⟩) = _
      rw [side_top, side_top, pj_top, pj_top, dval_pos s huv hm, hst u v huv hm, mul_assoc]

/-! ### the square -/

theorem sq_rel (P : Cocycle G (prism (stdSimplex 1))) :
    P.val ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) (by decide) *
      P.val ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) =
    P.val ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide) *
      P.val ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) :=
  (P.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) (by decide)).trans
    (P.cocycle ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) (by decide)).symm

theorem sq_ex (a h : G) : ∃ P : Cocycle G (prism (stdSimplex 1)),
    P.val ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) (by decide) = a ∧
    P.val ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) = h⁻¹ * (a * h) ∧
    P.val ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide) = h ∧
    P.val ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) = h := by
  have hd : dval (iv a) ⟨0, by omega⟩ ⟨1, by omega⟩ = a :=
    (dval_pos (iv a) Nat.zero_lt_one m01).trans (ev_iv a)
  refine ⟨gp (iv a) (fun _ => h), ?_, ?_, ?_, ?_⟩
  · show (1 : G)⁻¹ * (dval (iv a) ⟨0, by omega⟩ ⟨1, by omega⟩ * 1) = a
    rw [hd, inv_one, one_mul, mul_one]
  · show h⁻¹ * (dval (iv a) ⟨0, by omega⟩ ⟨1, by omega⟩ * h) = _
    rw [hd]
  · show (1 : G)⁻¹ * (dval (iv a) ⟨0, by omega⟩ ⟨0, by omega⟩ * h) = h
    rw [dval_self, inv_one, one_mul, one_mul]
  · show (1 : G)⁻¹ * (dval (iv a) ⟨1, by omega⟩ ⟨1, by omega⟩ * h) = h
    rw [dval_self, inv_one, one_mul, one_mul]

theorem square_iff (a b : G) : a * b = b * a ↔ SquareFillable a b := by
  constructor
  · intro h
    obtain ⟨P, h1, h2, h3, h4⟩ := sq_ex a b
    refine ⟨P, h1, ?_, h3, h4⟩
    rw [h2, h, inv_mul_cancel_left]
  · rintro ⟨P, h1, h2, h3, h4⟩
    have h := sq_rel P
    rw [h1, h2, h3, h4] at h
    exact h

theorem cyl_iff (a b : G) : (∃ h : G, b = h⁻¹ * a * h) ↔ CylinderHomotopic a b := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨P, h1, h2, h3, h4⟩ := sq_ex a h
    exact ⟨P, h1, by rw [h2, mul_assoc], h3.trans h4.symm⟩
  · rintro ⟨P, h1, h2, h3⟩
    have h := sq_rel P
    rw [h1, h2, h3] at h
    refine ⟨P.val ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide), ?_⟩
    rw [mul_assoc, h, inv_mul_cancel_left]

end

end OMA.GrSheaf

theorem OMA.solution : type_of% @OMA.S_mo_225332.main := by
  refine ⟨fun G _ => OMA.GrSheaf.part1 G, ?_, OMA.GrSheaf.part3, ?_, ?_, ?_, ?_⟩
  · intro F hF n d hd k K L f h
    exact OMA.GrSheaf.collapse hF hd k K L f h
  · intro G H _ _
    exact OMA.GrSheaf.hom_bij
  · intro G _ n K s t
    exact OMA.GrSheaf.prism_iff K s t
  · intro G _ a b
    exact OMA.GrSheaf.square_iff a b
  · intro G _ a b
    exact OMA.GrSheaf.cyl_iff a b
