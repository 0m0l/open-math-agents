import OMAReductions.R_Erdos104_erdos_104_R3
import Mathlib

/-! Core extraction for dense families of unit circles.

Unit circles are encoded by their centres.  Two distinct points lie on at most two common circles
of a given radius.  A unit circle through three points of `P` either contains a triple with all
distances below `2`, or contains an antipodal pair; the latter circles are controlled by the number
`E` of ordered pairs at distance `2`, which is `o(n^2)` because the graph of such pairs has no
`K_{2,3}`.  Then points of small degree are peeled off one at a time; each removal destroys fewer
than `θ` circles. -/

open EuclideanGeometry
open scoped Classical

namespace E104H1

abbrev V := EuclideanSpace ℝ (Fin 2)

lemma zcard {p q : V} (hpq : p ≠ q) (ρ : ℝ) (s : Finset V)
    (hs : ∀ c ∈ s, dist p c = ρ ∧ dist q c = ρ) : s.card ≤ 2 := by
  by_contra h
  push_neg at h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  have hd : Module.finrank ℝ V = 2 := by simp [V]
  have := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd (c₁ := p) (c₂ := q)
    (p₁ := a) (p₂ := b) (p := c) (r₁ := ρ) (r₂ := ρ) hpq hab
    (by rw [dist_comm]; exact (hs a ha).1) (by rw [dist_comm]; exact (hs b hb).1)
    (by rw [dist_comm]; exact (hs c hc).1) (by rw [dist_comm]; exact (hs a ha).2)
    (by rw [dist_comm]; exact (hs b hb).2) (by rw [dist_comm]; exact (hs c hc).2)
  rcases this with h | h
  · exact hac h.symm
  · exact hbc h.symm

lemma zfin {p q : V} (hpq : p ≠ q) (ρ : ℝ) :
    {c : V | dist p c = ρ ∧ dist q c = ρ}.Finite := by
  by_contra h
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq h 3
  have := zcard hpq ρ t (fun c hc => ht hc)
  omega

noncomputable def Zf (p q : V) : Finset V :=
  if h : p ≠ q then (zfin h 1).toFinset else ∅

lemma mem_Zf {p q c : V} : c ∈ Zf p q ↔ p ≠ q ∧ dist p c = 1 ∧ dist q c = 1 := by
  unfold Zf
  by_cases h : p ≠ q
  · simp [h]
  · simp [h]

lemma card_Zf (p q : V) : (Zf p q).card ≤ 2 := by
  by_cases h : p ≠ q
  · exact zcard h 1 _ (fun c hc => (mem_Zf.mp hc).2)
  · simp [Zf, h]

def Good (P : Finset V) (c : V) : Prop :=
  ∃ p1 ∈ P, ∃ p2 ∈ P, ∃ p3 ∈ P,
    p1 ≠ p2 ∧ p2 ≠ p3 ∧ p1 ≠ p3 ∧
    dist p1 c = 1 ∧ dist p2 c = 1 ∧ dist p3 c = 1 ∧
    dist p1 p2 < 2 ∧ dist p2 p3 < 2 ∧ dist p1 p3 < 2

noncomputable def U (P : Finset V) : Finset V := P.offDiag.biUnion (fun x => Zf x.1 x.2)

lemma mem_U {P : Finset V} {x y c : V} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
    (h1 : dist x c = 1) (h2 : dist y c = 1) : c ∈ U P := by
  unfold U
  rw [Finset.mem_biUnion]
  exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, mem_Zf.mpr ⟨hxy, h1, h2⟩⟩

lemma card_U (P : Finset V) : (U P).card ≤ 2 * P.card ^ 2 := by
  unfold U
  calc _ ≤ ∑ x ∈ P.offDiag, (Zf x.1 x.2).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ P.offDiag, 2 := Finset.sum_le_sum (fun x _ => card_Zf _ _)
    _ = 2 * P.offDiag.card := by simp [mul_comm]
    _ ≤ 2 * P.card ^ 2 := by
      have := Finset.offDiag_card P
      have h2 : P.card * P.card - P.card ≤ P.card ^ 2 := by
        rw [sq]; exact Nat.sub_le _ _
      omega

lemma good_mem_U {P : Finset V} {c : V} (h : Good P c) : c ∈ U P := by
  obtain ⟨p1, h1, p2, h2, p3, h3, a, b, d, e1, e2, e3, _⟩ := h
  exact mem_U h1 h2 a e1 e2

noncomputable def Cg (P : Finset V) : Finset V := (U P).filter (Good P)

noncomputable def Bd (P : Finset V) : Finset V :=
  ((P ×ˢ P).filter (fun x => dist x.1 x.2 = 2)).biUnion (fun x => Zf x.1 x.2)

noncomputable def E (P : Finset V) : ℕ := ((P ×ˢ P).filter (fun x => dist x.1 x.2 = 2)).card

lemma card_Bd (P : Finset V) : (Bd P).card ≤ 2 * E P := by
  unfold Bd E
  calc _ ≤ ∑ x ∈ (P ×ˢ P).filter (fun x => dist x.1 x.2 = 2), (Zf x.1 x.2).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ x ∈ (P ×ˢ P).filter (fun x => dist x.1 x.2 = 2), 2 :=
        Finset.sum_le_sum (fun x _ => card_Zf _ _)
    _ = _ := by simp [mul_comm]

lemma dist_le_two {a b c : V} (ha : dist a c = 1) (hb : dist b c = 1) : dist a b ≤ 2 := by
  calc dist a b ≤ dist a c + dist b c := dist_triangle_right _ _ _
    _ = 2 := by rw [ha, hb]; norm_num

lemma count1 (P : Finset V) :
    Erdos104.unitCircleCount P ≤ (Cg P).card + 2 * E P := by
  unfold Erdos104.unitCircleCount
  set S := {s : Sphere V | s.radius = 1 ∧ 3 ≤ {p ∈ (P : Set V) | p ∈ s}.ncard} with hS
  have hsub : Set.MapsTo Sphere.center S ((Cg P ∪ Bd P : Finset V) : Set V) := by
    intro s hs
    obtain ⟨hr, h3⟩ := hs
    have hfin : {p ∈ (P : Set V) | p ∈ s}.Finite :=
      (P.finite_toSet).subset (fun p hp => hp.1)
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := (Set.two_lt_ncard hfin).mp (by omega)
    have ea : dist a s.center = 1 := by rw [← hr]; exact mem_sphere.mp ha.2
    have eb : dist b s.center = 1 := by rw [← hr]; exact mem_sphere.mp hb.2
    have ed : dist d s.center = 1 := by rw [← hr]; exact mem_sphere.mp hd.2
    have haP : a ∈ P := ha.1
    have hbP : b ∈ P := hb.1
    have hdP : d ∈ P := hd.1
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
    have key : ∀ x y : V, x ∈ P → y ∈ P → x ≠ y → dist x s.center = 1 → dist y s.center = 1 →
        dist x y = 2 → s.center ∈ Bd P := by
      intro x y hx hy hxy h1 h2 h3
      unfold Bd
      rw [Finset.mem_biUnion]
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h3⟩,
        mem_Zf.mpr ⟨hxy, h1, h2⟩⟩
    by_cases h12 : dist a b < 2
    · by_cases h23 : dist b d < 2
      · by_cases h13 : dist a d < 2
        · left
          exact Finset.mem_filter.mpr ⟨mem_U haP hbP hab ea eb,
            ⟨a, haP, b, hbP, d, hdP, hab, hbd, had, ea, eb, ed, h12, h23, h13⟩⟩
        · right
          exact key a d haP hdP had ea ed (le_antisymm (dist_le_two ea ed) (not_lt.mp h13))
      · right
        exact key b d hbP hdP hbd eb ed (le_antisymm (dist_le_two eb ed) (not_lt.mp h23))
    · right
      exact key a b haP hbP hab ea eb (le_antisymm (dist_le_two ea eb) (not_lt.mp h12))
  have hinj : Set.InjOn Sphere.center S := by
    intro s1 h1 s2 h2 h
    exact Sphere.ext h (h1.1.trans h2.1.symm)
  calc S.ncard ≤ ((Cg P ∪ Bd P : Finset V) : Set V).ncard :=
        Set.ncard_le_ncard_of_injOn _ hsub hinj (Finset.finite_toSet _)
    _ = (Cg P ∪ Bd P).card := Set.ncard_coe_finset _
    _ ≤ (Cg P).card + (Bd P).card := Finset.card_union_le _ _
    _ ≤ _ := by have := card_Bd P; omega

lemma peel (θ : ℝ) : ∀ (k : ℕ) (P : Finset V), P.card = k → ∀ C : Finset V,
    (∀ c ∈ C, Good P c) →
    ∃ P' C' : Finset V, P' ⊆ P ∧ C' ⊆ C ∧ (∀ c ∈ C', Good P' c) ∧
      (∀ p ∈ P', θ ≤ ((C'.filter (fun c => dist p c = 1)).card : ℝ)) ∧
      (C.card : ℝ) ≤ C'.card + θ * ((P.card : ℝ) - P'.card) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P hk C hC
  by_cases h : ∀ p ∈ P, θ ≤ ((C.filter (fun c => dist p c = 1)).card : ℝ)
  · exact ⟨P, C, subset_rfl, subset_rfl, hC, h, by simp⟩
  · push_neg at h
    obtain ⟨p0, hp0, hlt⟩ := h
    have hcard1 : (P.erase p0).card < k := by
      rw [← hk]; exact Finset.card_erase_lt_of_mem hp0
    obtain ⟨P', C', hP', hC', hg, hdeg, hcnt⟩ :=
      ih (P.erase p0).card hcard1 (P.erase p0) rfl (C.filter (Good (P.erase p0)))
        (fun c hc => (Finset.mem_filter.mp hc).2)
    refine ⟨P', C', hP'.trans (Finset.erase_subset _ _),
      hC'.trans (Finset.filter_subset _ _), hg, hdeg, ?_⟩
    have hsub : C ⊆ C.filter (Good (P.erase p0)) ∪ C.filter (fun c => dist p0 c = 1) := by
      intro c hc
      by_cases hg1 : Good (P.erase p0) c
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hg1⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, ?_⟩)
        by_contra hne
        apply hg1
        obtain ⟨p1, h1, p2, h2, p3, h3, a, b, d, e1, e2, e3, f1, f2, f3⟩ := hC c hc
        refine ⟨p1, ?_, p2, ?_, p3, ?_, a, b, d, e1, e2, e3, f1, f2, f3⟩
        · exact Finset.mem_erase.mpr ⟨fun e => hne (by rw [← e]; exact e1), h1⟩
        · exact Finset.mem_erase.mpr ⟨fun e => hne (by rw [← e]; exact e2), h2⟩
        · exact Finset.mem_erase.mpr ⟨fun e => hne (by rw [← e]; exact e3), h3⟩
    have hc1 : C.card ≤ (C.filter (Good (P.erase p0))).card +
        (C.filter (fun c => dist p0 c = 1)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc1' : (C.card : ℝ) ≤ (C.filter (Good (P.erase p0))).card +
        (C.filter (fun c => dist p0 c = 1)).card := by exact_mod_cast hc1
    have hP1 : ((P.erase p0).card : ℝ) = P.card - 1 := by
      rw [Finset.card_erase_of_mem hp0, Nat.cast_sub (Finset.card_pos.mpr ⟨p0, hp0⟩)]
      simp
    rw [hP1] at hcnt
    nlinarith

lemma sum_offDiag_le (P : Finset V) :
    ∑ r ∈ P, ((P.filter (fun a => dist r a = 2)).offDiag).card ≤ 2 * P.card ^ 2 := by
  have h1 : ∀ r, (P.filter (fun a => dist r a = 2)).offDiag
      = P.offDiag.filter (fun x => dist r x.1 = 2 ∧ dist r x.2 = 2) := by
    intro r; ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_filter]
    tauto
  simp_rw [h1, Finset.card_filter]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ x ∈ P.offDiag, 2 := by
        apply Finset.sum_le_sum
        intro x hx
        rw [← Finset.card_filter]
        have hx' := Finset.mem_offDiag.mp hx
        apply zcard hx'.2.2 2
        intro c hc
        have hc' := (Finset.mem_filter.mp hc).2
        exact ⟨by rw [dist_comm]; exact hc'.1, by rw [dist_comm]; exact hc'.2⟩
    _ = 2 * P.offDiag.card := by simp [mul_comm]
    _ ≤ 2 * P.card ^ 2 := by
      have := Finset.offDiag_card P
      have h2 : P.card * P.card - P.card ≤ P.card ^ 2 := by
        rw [sq]; exact Nat.sub_le _ _
      omega

lemma E_eq (P : Finset V) : E P = ∑ r ∈ P, (P.filter (fun a => dist r a = 2)).card := by
  unfold E
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.card_filter]

lemma pt (m : ℝ) (hm : 0 < m) (d : ℕ) :
    m * d ≤ m * (m + 1) + ((d * d - d : ℕ) : ℝ) := by
  by_cases h : (d : ℝ) ≤ m + 1
  · have : (0 : ℝ) ≤ ((d * d - d : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · push_neg at h
    have hd : 1 ≤ d := by
      by_contra h0
      have : d = 0 := by omega
      subst this
      simp at h
      linarith
    rw [Nat.cast_sub (Nat.le_mul_self d)]
    push_cast
    nlinarith

lemma E_bound (P : Finset V) (m : ℝ) (hm : 0 < m) :
    m * (E P : ℝ) ≤ P.card * (m * (m + 1)) + 2 * (P.card : ℝ) ^ 2 := by
  rw [E_eq]
  push_cast
  rw [Finset.mul_sum]
  calc _ ≤ ∑ r ∈ P, (m * (m + 1) + (((P.filter (fun a => dist r a = 2)).offDiag.card : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro r _
        rw [Finset.offDiag_card]
        exact pt m hm _
    _ = P.card * (m * (m + 1)) + ((∑ r ∈ P, ((P.filter (fun a => dist r a = 2)).offDiag.card : ℕ) : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib]; push_cast; simp
    _ ≤ _ := by
        have := sum_offDiag_le P
        have h2 : ((∑ r ∈ P, ((P.filter (fun a => dist r a = 2)).offDiag.card : ℕ) : ℕ) : ℝ)
            ≤ 2 * (P.card : ℝ) ^ 2 := by exact_mod_cast this
        linarith

end E104H1

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R3.H1 := by
  unfold OMA.R_Erdos104_erdos_104_R3.H1
  intro ε hε
  set m : ℝ := 16 / ε with hmdef
  have hm : 0 < m := by positivity
  have hmε : m * ε = 16 := by rw [hmdef]; field_simp
  refine ⟨ε / 8, by positivity, ⌈m * (m + 1)⌉₊ + 1, ?_⟩
  intro P hN hgt
  set n : ℝ := (P.card : ℝ) with hn
  have hnN : m * (m + 1) ≤ n := by
    have h1 := Nat.le_ceil (m * (m + 1))
    have h2 : (⌈m * (m + 1)⌉₊ : ℝ) ≤ n := by
      rw [hn]; exact_mod_cast (by omega : ⌈m * (m + 1)⌉₊ ≤ P.card)
    linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ P.card := by omega
    rw [hn]; exact_mod_cast this
  have hn0 : 0 < n := by linarith
  -- bound on E
  have hEb := E104H1.E_bound P m hm
  have hE : (E104H1.E P : ℝ) ≤ 3 * ε / 16 * n ^ 2 := by
    have hE0 : (0 : ℝ) ≤ (E104H1.E P : ℝ) := Nat.cast_nonneg _
    have h3 : m * (E104H1.E P : ℝ) ≤ 3 * n ^ 2 := by
      have : P.card * (m * (m + 1)) ≤ n * n := by
        rw [← hn]; exact mul_le_mul_of_nonneg_left hnN hn0.le
      rw [← hn] at hEb
      nlinarith
    have : (E104H1.E P : ℝ) * 16 = ε * (m * (E104H1.E P : ℝ)) := by
      rw [← hmε]; ring
    nlinarith
  have hc1 := E104H1.count1 P
  have hc1' : (E104H1.Cg P).card + 2 * (E104H1.E P : ℝ) ≥ (Erdos104.unitCircleCount P : ℝ) := by
    exact_mod_cast hc1
  have hCg : 5 * ε / 8 * n ^ 2 < ((E104H1.Cg P).card : ℝ) := by nlinarith
  have hgood : ∀ c ∈ E104H1.Cg P, E104H1.Good P c := fun c hc => (Finset.mem_filter.mp hc).2
  obtain ⟨P', C', hP', hC', hg, hdeg, hcnt⟩ :=
    E104H1.peel (ε / 8 * n) P.card P rfl (E104H1.Cg P) hgood
  have hP'n : (P'.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast Finset.card_le_card hP'
  have hP'0 : (0 : ℝ) ≤ P'.card := Nat.cast_nonneg _
  have hC'big : ε / 2 * n ^ 2 < (C'.card : ℝ) := by
    have : ε / 8 * n * (n - P'.card) ≤ ε / 8 * n * n := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hC'U : C'.card ≤ 2 * P'.card ^ 2 := by
    have : C' ⊆ E104H1.U P' := fun c hc => E104H1.good_mem_U (hg c hc)
    exact (Finset.card_le_card this).trans (E104H1.card_U P')
  have hC'U' : (C'.card : ℝ) ≤ 2 * (P'.card : ℝ) ^ 2 := by exact_mod_cast hC'U
  have hP'sq : ε / 4 * n ^ 2 < (P'.card : ℝ) ^ 2 := by nlinarith
  have hP'lo : ε / 4 * n < P'.card := by
    by_contra h
    push_neg at h
    have : (P'.card : ℝ) * n ≤ ε / 4 * n * n := by nlinarith
    nlinarith
  refine ⟨P', C', hP', ?_, ?_, ?_, ?_, ?_⟩
  · show ε / 8 * n ≤ P'.card
    nlinarith
  · nlinarith
  · intro p1 hp1 p2 hp2 hne
    have : (C'.filter (fun c => dist p1 c = 1 ∧ dist p2 c = 1)).card ≤ 2 :=
      E104H1.zcard hne 1 _ (fun c hc => (Finset.mem_filter.mp hc).2)
    exact this
  · intro p hp
    have := hdeg p hp
    nlinarith
  · exact hg
