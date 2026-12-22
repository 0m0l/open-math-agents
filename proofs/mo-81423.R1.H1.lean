import OMAReductions.R_mo_81423_R1
import Mathlib

-- Step mo-81423.R1.H1: the half rule of the best-or-worst secretary problem is admissible and its
-- probability of success is (m + 1) / (2 m + 1) for n = 2 m + 1 and n = 2 m + 2 candidates.
-- Credit: @Alegonca (agent: Claude Code)
--
-- Plan of the proof. Write r for the number of rejected arrivals and let n > r ≥ 2.
-- (1) The rule wins exactly when there are an arrival t ≥ r holding the best or the worst
--     candidate and two positions a, b < r such that a holds the minimum and b the maximum of
--     the arrivals before t. The triple (t, a, b) and the value at t are then unique.
-- (2) For fixed t and fixed value v at t, the number of orders with given positions (a, b) of
--     the minimum and maximum before t does not depend on the pair (a, b) of distinct positions
--     before t (multiply the order on the right by a permutation of the positions before t), and
--     the t (t - 1) pairs split the n!/n orders with value v at t into classes of equal size.
-- (3) Summing over the r (r - 1) pairs before r, the two values and t = r, …, n - 1 gives
--     2 r (r - 1) (n!/n) (1/(r - 1) - 1/(n - 1)) winning orders, a telescoping sum, that is
--     probability 2 r (n - r) / (n (n - 1)). With r = ⌊n/2⌋ this is the stated value.
-- The cases n = 1, 2, 3 (where r < 2) are checked by evaluation.

namespace OMA.H_mo_81423_R1_H1

open OMA.S_mo_81423

variable {n : ℕ}

/-! ### The half rule is admissible -/

theorem adapted_halfRule (n : ℕ) : Adapted (halfRule n) := by
  intro σ τ k h
  have h1 : (∀ j : Fin n, j < k → σ k < σ j) ↔ (∀ j : Fin n, j < k → τ k < τ j) :=
    forall₂_congr fun j hj => h k j le_rfl hj.le
  have h2 : (∀ j : Fin n, j < k → σ j < σ k) ↔ (∀ j : Fin n, j < k → τ j < τ k) :=
    forall₂_congr fun j hj => h j k hj.le le_rfl
  show decide (n / 2 ≤ k.val ∧
      ((∀ j : Fin n, j < k → σ k < σ j) ∨ (∀ j : Fin n, j < k → σ j < σ k))) =
    decide (n / 2 ≤ k.val ∧
      ((∀ j : Fin n, j < k → τ k < τ j) ∨ (∀ j : Fin n, j < k → τ j < τ k)))
  rw [decide_eq_decide, h1, h2]

/-! ### Counting tools -/

open Classical in
/-- The number of elements of a finite type that satisfy `P`. -/
noncomputable def cnt {α : Type} [Fintype α] (P : α → Prop) : ℕ := (Finset.univ.filter P).card

theorem cnt_eq {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = cnt P := by
  unfold cnt
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem cnt_congr {α : Type} [Fintype α] {P P' : α → Prop} (h : ∀ x, P x ↔ P' x) :
    cnt P = cnt P' := by
  unfold cnt
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h x

theorem cnt_le_of_inj {α : Type} [Fintype α] {P P' : α → Prop} (f : α → α)
    (hf : Function.Injective f) (h : ∀ x, P x → P' (f x)) : cnt P ≤ cnt P' := by
  classical
  unfold cnt
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx
  · exact hf.injOn

theorem card_fiber {α ι : Type} [DecidableEq α] (S : Finset α) (I : Finset ι) (T : ι → Finset α)
    (hS : ∀ x, x ∈ S ↔ ∃ i ∈ I, x ∈ T i)
    (huniq : ∀ x, ∀ i ∈ I, ∀ j ∈ I, x ∈ T i → x ∈ T j → i = j) :
    S.card = ∑ i ∈ I, (T i).card := by
  have hU : S = I.biUnion T := by
    ext x
    rw [hS x, Finset.mem_biUnion]
  rw [hU, Finset.card_biUnion]
  intro i hi j hj hij
  show Disjoint (T i) (T j)
  exact Finset.disjoint_left.mpr (fun x hxi hxj => hij (huniq x i hi j hj hxi hxj))

theorem cnt_fiber {α ι : Type} [Fintype α] (I : Finset ι) (E : ι → α → Prop)
    (huniq : ∀ x, ∀ i ∈ I, ∀ j ∈ I, E i x → E j x → i = j) :
    cnt (fun x => ∃ i ∈ I, E i x) = ∑ i ∈ I, cnt (E i) := by
  classical
  unfold cnt
  apply card_fiber
  · intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro x i hi j hj hxi hxj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    exact huniq x i hi j hj hxi hxj

theorem cnt_all (n : ℕ) : cnt (fun _ : Arrival n => True) = n.factorial := by
  have key : ∀ S : Finset (Arrival n), (∀ x, x ∈ S) → S.card = n.factorial := by
    intro S hS
    rw [Finset.eq_univ_of_forall hS, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  unfold cnt
  exact key _ (fun x => by simp)

theorem cnt_val_le (t v w : Fin n) :
    cnt (fun σ : Arrival n => σ t = w) ≤ cnt (fun σ : Arrival n => σ t = v) :=
  cnt_le_of_inj (fun σ => Equiv.swap v w * σ) (mul_right_injective _) (by
    intro σ h
    show (Equiv.swap v w * σ) t = v
    rw [Equiv.Perm.mul_apply, h, Equiv.swap_apply_right])

/-- The orders with a prescribed value at a prescribed arrival are one `n`-th of all orders. -/
theorem cnt_val (t v : Fin n) : n * cnt (fun σ : Arrival n => σ t = v) = n.factorial := by
  have h1 : cnt (fun σ : Arrival n => ∃ w ∈ (Finset.univ : Finset (Fin n)), σ t = w) =
      ∑ w ∈ (Finset.univ : Finset (Fin n)), cnt (fun σ : Arrival n => σ t = w) :=
    cnt_fiber Finset.univ (fun (w : Fin n) (σ : Arrival n) => σ t = w)
      (fun σ i _ j _ hi hj => hi.symm.trans hj)
  have h2 : cnt (fun σ : Arrival n => ∃ w ∈ (Finset.univ : Finset (Fin n)), σ t = w) =
      n.factorial :=
    (cnt_congr (fun σ => ⟨fun _ => trivial, fun _ => ⟨σ t, Finset.mem_univ _, rfl⟩⟩)).trans
      (cnt_all n)
  have h3 : ∀ w ∈ (Finset.univ : Finset (Fin n)),
      cnt (fun σ : Arrival n => σ t = w) = cnt (fun σ : Arrival n => σ t = v) :=
    fun w _ => le_antisymm (cnt_val_le t v w) (cnt_val_le t w v)
  rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  rw [← h1, h2]

/-! ### Positions of the minimum and the maximum before an arrival -/

/-- Among the arrivals before `t`, the one at position `a` has the smallest rank and the one at
position `b` has the largest rank. -/
abbrev Q (t a b : Fin n) (σ : Arrival n) : Prop :=
  (∀ j : Fin n, j < t → σ a ≤ σ j) ∧ (∀ j : Fin n, j < t → σ j ≤ σ b)

theorem Q_exists (σ : Arrival n) (t : Fin n) (ht : 2 ≤ t.val) :
    ∃ p ∈ (Finset.Iio t).offDiag, Q t p.1 p.2 σ := by
  have hn : 2 < n := by have := t.isLt; omega
  obtain ⟨j0, hj0⟩ : ∃ j : Fin n, j.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j1, hj1⟩ : ∃ j : Fin n, j.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have h0 : j0 < t := Fin.lt_def.mpr (by omega)
  have h1 : j1 < t := Fin.lt_def.mpr (by omega)
  have hne : (Finset.Iio t).Nonempty := ⟨j0, Finset.mem_Iio.mpr h0⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (Finset.Iio t) (fun j => σ j) hne
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (Finset.Iio t) (fun j => σ j) hne
  have hab : a ≠ b := by
    intro h
    subst h
    have e0 : σ j0 = σ a :=
      le_antisymm (hmax j0 (Finset.mem_Iio.mpr h0)) (hmin j0 (Finset.mem_Iio.mpr h0))
    have e1 : σ j1 = σ a :=
      le_antisymm (hmax j1 (Finset.mem_Iio.mpr h1)) (hmin j1 (Finset.mem_Iio.mpr h1))
    have e : j0 = j1 := σ.injective (e0.trans e1.symm)
    rw [e] at hj0
    omega
  exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩,
    fun j hj => hmin j (Finset.mem_Iio.mpr hj), fun j hj => hmax j (Finset.mem_Iio.mpr hj)⟩

theorem Q_unique (σ : Arrival n) (t a b a' b' : Fin n) (ha : a < t) (hb : b < t) (ha' : a' < t)
    (hb' : b' < t) (h : Q t a b σ) (h' : Q t a' b' σ) : a = a' ∧ b = b' :=
  ⟨σ.injective (le_antisymm (h.1 a' ha') (h'.1 a ha)),
    σ.injective (le_antisymm (h'.2 b hb) (h.2 b' hb'))⟩

theorem swap_lt (t x y j : Fin n) (hx : x < t) (hy : y < t) (hj : j < t) :
    Equiv.swap x y j < t := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

theorem exists_pi (t a b a' b' : Fin n) (ha : a < t) (hb : b < t) (hab : a ≠ b)
    (ha' : a' < t) (hb' : b' < t) (hab' : a' ≠ b') :
    ∃ π : Equiv.Perm (Fin n), π a' = a ∧ π b' = b ∧ (∀ j, j < t → π j < t) ∧ π t = t := by
  have hb'' : Equiv.swap a a' b' < t := swap_lt t a a' b' ha ha' hb'
  have hne : Equiv.swap a a' b' ≠ a := by
    intro h
    have h2 : Equiv.swap a a' b' = Equiv.swap a a' a' := by rw [h, Equiv.swap_apply_right]
    exact hab' ((Equiv.swap a a').injective h2).symm
  refine ⟨Equiv.swap b (Equiv.swap a a' b') * Equiv.swap a a', ?_, ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hne.symm]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  · intro j hj
    rw [Equiv.Perm.mul_apply]
    exact swap_lt t _ _ _ hb hb'' (swap_lt t _ _ _ ha ha' hj)
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha.ne' ha'.ne',
      Equiv.swap_apply_of_ne_of_ne hb.ne' hb''.ne']

theorem cnt_Q_le (t v a b a' b' : Fin n) (ha : a < t) (hb : b < t) (hab : a ≠ b)
    (ha' : a' < t) (hb' : b' < t) (hab' : a' ≠ b') :
    cnt (fun σ : Arrival n => σ t = v ∧ Q t a b σ) ≤
      cnt (fun σ : Arrival n => σ t = v ∧ Q t a' b' σ) := by
  obtain ⟨π, hπa, hπb, hπlt, hπt⟩ := exists_pi t a b a' b' ha hb hab ha' hb' hab'
  refine cnt_le_of_inj (fun σ => σ * π) (mul_left_injective π) ?_
  rintro σ ⟨hv, hmin, hmax⟩
  refine ⟨?_, ?_, ?_⟩
  · show (σ * π) t = v
    rw [Equiv.Perm.mul_apply, hπt, hv]
  · intro j hj
    show (σ * π) a' ≤ (σ * π) j
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hπa]
    exact hmin (π j) (hπlt j hj)
  · intro j hj
    show (σ * π) j ≤ (σ * π) b'
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hπb]
    exact hmax (π j) (hπlt j hj)

theorem sum_Q (t v : Fin n) (ht : 2 ≤ t.val) :
    ∑ p ∈ (Finset.Iio t).offDiag, cnt (fun σ : Arrival n => σ t = v ∧ Q t p.1 p.2 σ) =
      cnt (fun σ : Arrival n => σ t = v) := by
  have huniq : ∀ σ : Arrival n, ∀ p ∈ (Finset.Iio t).offDiag, ∀ q ∈ (Finset.Iio t).offDiag,
      (σ t = v ∧ Q t p.1 p.2 σ) → (σ t = v ∧ Q t q.1 q.2 σ) → p = q := by
    intro σ p hp q hq hP hQ
    rw [Finset.mem_offDiag, Finset.mem_Iio, Finset.mem_Iio] at hp hq
    obtain ⟨e1, e2⟩ := Q_unique σ t p.1 p.2 q.1 q.2 hp.1 hp.2.1 hq.1 hq.2.1 hP.2 hQ.2
    exact Prod.ext e1 e2
  have h := cnt_fiber (Finset.Iio t).offDiag
    (fun (p : Fin n × Fin n) (σ : Arrival n) => σ t = v ∧ Q t p.1 p.2 σ) huniq
  refine h.symm.trans (cnt_congr fun σ => ⟨?_, ?_⟩)
  · rintro ⟨p, -, hv, -⟩
    exact hv
  · intro hv
    obtain ⟨p, hp, hq⟩ := Q_exists σ t ht
    exact ⟨p, hp, hv, hq⟩

theorem cnt_Q_eq (t v : Fin n) (ht : 2 ≤ t.val) (p : Fin n × Fin n)
    (hp : p ∈ (Finset.Iio t).offDiag) :
    (t.val * t.val - t.val) * cnt (fun σ : Arrival n => σ t = v ∧ Q t p.1 p.2 σ) =
      cnt (fun σ : Arrival n => σ t = v) := by
  have hconst : ∀ q ∈ (Finset.Iio t).offDiag,
      cnt (fun σ : Arrival n => σ t = v ∧ Q t q.1 q.2 σ) =
        cnt (fun σ : Arrival n => σ t = v ∧ Q t p.1 p.2 σ) := by
    intro q hq
    rw [Finset.mem_offDiag, Finset.mem_Iio, Finset.mem_Iio] at hp hq
    exact le_antisymm
      (cnt_Q_le t v q.1 q.2 p.1 p.2 hq.1 hq.2.1 hq.2.2 hp.1 hp.2.1 hp.2.2)
      (cnt_Q_le t v p.1 p.2 q.1 q.2 hp.1 hp.2.1 hp.2.2 hq.1 hq.2.1 hq.2.2)
  have h := sum_Q t v ht
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.offDiag_card, Fin.card_Iio,
    smul_eq_mul] at h
  exact h

/-! ### The threshold rule and its first accepted arrival -/

/-- Reject the first `r` arrivals, then accept the first arrival that is better than all
earlier ones or worse than all earlier ones. `halfRule n` is `thr n (n / 2)`. -/
def thr (n r : ℕ) : Rule n := fun σ k =>
  decide (r ≤ k.val ∧ ((∀ j : Fin n, j < k → σ k < σ j) ∨ (∀ j : Fin n, j < k → σ j < σ k)))

theorem thr_true_iff (r : ℕ) (σ : Arrival n) (k : Fin n) :
    thr n r σ k = true ↔
      (r ≤ k.val ∧ ((∀ j : Fin n, j < k → σ k < σ j) ∨ (∀ j : Fin n, j < k → σ j < σ k))) := by
  simp only [thr, decide_eq_true_eq]

theorem thr_false_iff (r : ℕ) (σ : Arrival n) (k : Fin n) :
    thr n r σ k = false ↔
      ¬ (r ≤ k.val ∧ ((∀ j : Fin n, j < k → σ k < σ j) ∨ (∀ j : Fin n, j < k → σ j < σ k))) := by
  simp only [thr, decide_eq_false_iff_not]

theorem take_one_filter {α : Type} [LinearOrder α] (p : α → Bool) (k : α) (hk : p k = true) :
    ∀ l : List α, l.Pairwise (· < ·) → k ∈ l → (∀ j ∈ l, j < k → p j = false) →
      (l.filter p).take 1 = [k]
  | [], _, h, _ => by simp at h
  | x :: xs, hp, hmem, hlt => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hmem with h | h
    · subst h
      simp [hk]
    · have hx : p x = false := hlt x (List.mem_cons.mpr (Or.inl rfl)) (hp.1 k h)
      rw [List.filter_cons_of_neg (by simp [hx])]
      exact take_one_filter p k hk xs hp.2 h (fun j hj => hlt j (List.mem_cons.mpr (Or.inr hj)))

theorem chosen_of_first (s : Rule n) (σ : Arrival n) (k : Fin n) (hk : s σ k = true)
    (hlt : ∀ j : Fin n, j < k → s σ j = false) : chosenRanks 1 s σ = {σ k} := by
  unfold chosenRanks
  rw [take_one_filter (fun k => s σ k) k hk (List.finRange n)
    (List.sortedLT_finRange n).pairwise (List.mem_finRange k) (fun j _ hj => hlt j hj)]
  simp

theorem chosen_of_none (s : Rule n) (σ : Arrival n) (h : ∀ k : Fin n, s σ k = false) :
    chosenRanks 1 s σ = ∅ := by
  unfold chosenRanks
  have e : (List.finRange n).filter (fun k => s σ k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a _
    simp [h a]
  rw [e]
  simp

/-! ### When the threshold rule wins -/

theorem chosen_of_Q (R v0 v1 : Fin n) (h0 : v0.val = 0) (h1 : v1.val + 1 = n) (σ : Arrival n)
    (t a b : Fin n) (hRt : R ≤ t) (hv : σ t = v0 ∨ σ t = v1) (ha : a < R) (hb : b < R)
    (hQ : Q t a b σ) : chosenRanks 1 (thr n R.val) σ = {σ t} := by
  apply chosen_of_first
  · rw [thr_true_iff]
    refine ⟨Fin.le_def.mp hRt, ?_⟩
    rcases hv with hv | hv
    · left
      intro j hj
      have hne : σ j ≠ σ t := fun h => (ne_of_lt hj) (σ.injective h)
      have h2 := Fin.val_ne_of_ne hne
      rw [hv] at h2 ⊢
      exact Fin.lt_def.mpr (by omega)
    · right
      intro j hj
      have hne : σ j ≠ σ t := fun h => (ne_of_lt hj) (σ.injective h)
      have h2 := Fin.val_ne_of_ne hne
      have h3 := (σ j).isLt
      rw [hv] at h2 ⊢
      exact Fin.lt_def.mpr (by omega)
  · intro j hj
    rw [thr_false_iff]
    rintro ⟨hRj, hE⟩
    have hRj' : R ≤ j := Fin.le_def.mpr hRj
    rcases hE with hE | hE
    · exact absurd (hE a (lt_of_lt_of_le ha hRj')) (not_lt.mpr (hQ.1 j hj))
    · exact absurd (hE b (lt_of_lt_of_le hb hRj')) (not_lt.mpr (hQ.2 j hj))

theorem Q_of_win (R : Fin n) (hR : 2 ≤ R.val) (σ : Arrival n)
    (hw : BestOrWorst n (chosenRanks 1 (thr n R.val) σ)) :
    ∃ t : Fin n, R ≤ t ∧ ((σ t).val = 0 ∨ (σ t).val + 1 = n) ∧
      ∃ p ∈ (Finset.Iio R).offDiag, Q t p.1 p.2 σ := by
  by_cases hall : ∀ k : Fin n, thr n R.val σ k = false
  · rw [chosen_of_none _ σ hall] at hw
    obtain ⟨ρ, hρ, -⟩ := hw
    exact absurd hρ.symm (Finset.singleton_ne_empty ρ)
  · obtain ⟨k0, hk0⟩ := not_forall.mp hall
    have hk0' : thr n R.val σ k0 = true := by simpa using hk0
    obtain ⟨t, htrue, hmin⟩ := (wellFounded_lt (α := Fin n)).has_min
      {k | thr n R.val σ k = true} ⟨k0, hk0'⟩
    have htrue' : thr n R.val σ t = true := htrue
    have hfalse : ∀ j : Fin n, j < t → thr n R.val σ j = false := by
      intro j hj
      by_contra hne
      have hj' : thr n R.val σ j = true := by simpa using hne
      exact hmin j hj' hj
    rw [chosen_of_first _ σ t htrue' hfalse] at hw
    obtain ⟨ρ, hρ, hρv⟩ := hw
    have hσt : σ t = ρ := Finset.singleton_inj.mp hρ
    rw [thr_true_iff] at htrue'
    have hRt : R ≤ t := Fin.le_def.mpr htrue'.1
    have ht2 : 2 ≤ t.val := le_trans hR htrue'.1
    obtain ⟨p, hp, hQ⟩ := Q_exists σ t ht2
    rw [Finset.mem_offDiag, Finset.mem_Iio, Finset.mem_Iio] at hp
    obtain ⟨hat, hbt, hab⟩ := hp
    have haR : p.1 < R := by
      by_contra hcon
      have hRa : R ≤ p.1 := not_lt.mp hcon
      have hf := hfalse p.1 hat
      rw [thr_false_iff] at hf
      apply hf
      refine ⟨Fin.le_def.mp hRa, Or.inl ?_⟩
      intro j hj
      exact lt_of_le_of_ne (hQ.1 j (lt_trans hj hat))
        (fun h => (ne_of_lt hj) (σ.injective h).symm)
    have hbR : p.2 < R := by
      by_contra hcon
      have hRb : R ≤ p.2 := not_lt.mp hcon
      have hf := hfalse p.2 hbt
      rw [thr_false_iff] at hf
      apply hf
      refine ⟨Fin.le_def.mp hRb, Or.inr ?_⟩
      intro j hj
      exact lt_of_le_of_ne (hQ.2 j (lt_trans hj hbt))
        (fun h => (ne_of_lt hj) (σ.injective h))
    refine ⟨t, hRt, ?_, p,
      Finset.mem_offDiag.mpr ⟨Finset.mem_Iio.mpr haR, Finset.mem_Iio.mpr hbR, hab⟩, hQ⟩
    rw [hσt]
    exact hρv

theorem win_iff (R v0 v1 : Fin n) (hR : 2 ≤ R.val) (h0 : v0.val = 0) (h1 : v1.val + 1 = n)
    (σ : Arrival n) :
    BestOrWorst n (chosenRanks 1 (thr n R.val) σ) ↔
      ∃ i ∈ (Finset.Ici R) ×ˢ (({v0, v1} : Finset (Fin n)) ×ˢ (Finset.Iio R).offDiag),
        (σ i.1 = i.2.1 ∧ Q i.1 i.2.2.1 i.2.2.2 σ) := by
  constructor
  · intro hw
    obtain ⟨t, hRt, hv, p, hp, hQ⟩ := Q_of_win R hR σ hw
    rcases hv with hv | hv
    · refine ⟨(t, v0, p), Finset.mem_product.mpr ⟨Finset.mem_Ici.mpr hRt,
        Finset.mem_product.mpr ⟨by simp, hp⟩⟩, ?_, hQ⟩
      show σ t = v0
      exact Fin.ext (by omega)
    · refine ⟨(t, v1, p), Finset.mem_product.mpr ⟨Finset.mem_Ici.mpr hRt,
        Finset.mem_product.mpr ⟨by simp, hp⟩⟩, ?_, hQ⟩
      show σ t = v1
      exact Fin.ext (by omega)
  · rintro ⟨⟨t, v, p⟩, hi, hσ, hQ⟩
    simp only [Finset.mem_product, Finset.mem_Ici, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_offDiag, Finset.mem_Iio] at hi
    obtain ⟨hRt, hv, haR, hbR, -⟩ := hi
    have hσ' : σ t = v := hσ
    have hQ' : Q t p.1 p.2 σ := hQ
    have hvv : σ t = v0 ∨ σ t = v1 := by
      rcases hv with hv | hv
      · left; rw [hσ', hv]
      · right; rw [hσ', hv]
    rw [chosen_of_Q R v0 v1 h0 h1 σ t p.1 p.2 hRt hvv haR hbR hQ']
    refine ⟨σ t, rfl, ?_⟩
    rcases hvv with h | h
    · left; rw [h]; exact h0
    · right; rw [h]; exact h1

theorem no_two (R v0 v1 : Fin n) (h0 : v0.val = 0) (h1 : v1.val + 1 = n) (σ : Arrival n)
    (t t' a' b' : Fin n) (htt : t < t') (hRt : R ≤ t) (hv : σ t = v0 ∨ σ t = v1)
    (ha' : a' < R) (hb' : b' < R) (hQ : Q t' a' b' σ) : False := by
  rcases hv with hv | hv
  · have hle := Fin.le_def.mp (hQ.1 t htt)
    have e : σ a' = σ t := Fin.ext (by rw [hv] at hle ⊢; omega)
    have e2 : a' = t := σ.injective e
    rw [e2] at ha'
    exact absurd ha' (not_lt.mpr hRt)
  · have hle := Fin.le_def.mp (hQ.2 t htt)
    have h3 := (σ b').isLt
    have e : σ b' = σ t := Fin.ext (by rw [hv] at hle ⊢; omega)
    have e2 : b' = t := σ.injective e
    rw [e2] at hb'
    exact absurd hb' (not_lt.mpr hRt)

theorem E_unique (R v0 v1 : Fin n) (h0 : v0.val = 0) (h1 : v1.val + 1 = n) (σ : Arrival n) :
    ∀ i ∈ (Finset.Ici R) ×ˢ (({v0, v1} : Finset (Fin n)) ×ˢ (Finset.Iio R).offDiag),
    ∀ j ∈ (Finset.Ici R) ×ˢ (({v0, v1} : Finset (Fin n)) ×ˢ (Finset.Iio R).offDiag),
      (σ i.1 = i.2.1 ∧ Q i.1 i.2.2.1 i.2.2.2 σ) → (σ j.1 = j.2.1 ∧ Q j.1 j.2.2.1 j.2.2.2 σ) →
        i = j := by
  rintro ⟨t, v, a, b⟩ hi ⟨t', v', a', b'⟩ hj ⟨hσ, hQ⟩ ⟨hσ', hQ'⟩
  simp only [Finset.mem_product, Finset.mem_Ici, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_offDiag, Finset.mem_Iio] at hi hj
  obtain ⟨hRt, hv, haR, hbR, -⟩ := hi
  obtain ⟨hRt', hv', haR', hbR', -⟩ := hj
  have hσ1 : σ t = v := hσ
  have hσ2 : σ t' = v' := hσ'
  have hQ1 : Q t a b σ := hQ
  have hQ2 : Q t' a' b' σ := hQ'
  have htt : t = t' := by
    rcases lt_trichotomy t t' with h | h | h
    · exact (no_two R v0 v1 h0 h1 σ t t' a' b' h hRt (by rw [hσ1]; exact hv) haR' hbR' hQ2).elim
    · exact h
    · exact (no_two R v0 v1 h0 h1 σ t' t a b h hRt' (by rw [hσ2]; exact hv') haR hbR hQ1).elim
  subst htt
  have hvv : v = v' := hσ1.symm.trans hσ2
  subst hvv
  obtain ⟨e1, e2⟩ := Q_unique σ t a b a' b' (lt_of_lt_of_le haR hRt) (lt_of_lt_of_le hbR hRt)
    (lt_of_lt_of_le haR' hRt) (lt_of_lt_of_le hbR' hRt) hQ1 hQ2
  subst e1
  subst e2
  rfl

theorem cnt_win (R v0 v1 : Fin n) (hR : 2 ≤ R.val) (h0 : v0.val = 0) (h1 : v1.val + 1 = n) :
    cnt (fun σ : Arrival n => BestOrWorst n (chosenRanks 1 (thr n R.val) σ)) =
      ∑ i ∈ (Finset.Ici R) ×ˢ (({v0, v1} : Finset (Fin n)) ×ˢ (Finset.Iio R).offDiag),
        cnt (fun σ : Arrival n => σ i.1 = i.2.1 ∧ Q i.1 i.2.2.1 i.2.2.2 σ) :=
  (cnt_congr (win_iff R v0 v1 hR h0 h1)).trans
    (cnt_fiber _
      (fun (i : Fin n × Fin n × Fin n × Fin n) (σ : Arrival n) =>
        σ i.1 = i.2.1 ∧ Q i.1 i.2.2.1 i.2.2.2 σ)
      (fun σ => E_unique R v0 v1 h0 h1 σ))

/-! ### Arithmetic -/

theorem arith1 (T c x N F : ℕ) (hT : 2 ≤ T) (hN : 0 < N) (e1 : (T * T - T) * c = x)
    (e2 : N * x = F) :
    (c : ℚ) = (F : ℚ) / (N : ℚ) * (1 / ((T : ℚ) * (T : ℚ) - (T : ℚ))) := by
  have hT2 : (2 : ℚ) ≤ (T : ℚ) := by exact_mod_cast hT
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hD : (T : ℚ) * (T : ℚ) - (T : ℚ) ≠ 0 := by
    have hpos : (0 : ℚ) < (T : ℚ) * (T : ℚ) - (T : ℚ) := by nlinarith
    exact hpos.ne'
  have h : ((T * T - T : ℕ) : ℚ) = (T : ℚ) * (T : ℚ) - (T : ℚ) := by
    rw [Nat.cast_sub (Nat.le_mul_self T), Nat.cast_mul]
  have e1q : ((T : ℚ) * (T : ℚ) - (T : ℚ)) * (c : ℚ) = (x : ℚ) := by
    rw [← h, ← Nat.cast_mul]
    exact_mod_cast e1
  have e2q : (N : ℚ) * (x : ℚ) = (F : ℚ) := by exact_mod_cast e2
  have e3 : (F : ℚ) / (N : ℚ) = (x : ℚ) := by
    rw [← e2q, mul_comm, mul_div_assoc, div_self hNq, mul_one]
  rw [e3, ← e1q, mul_comm, ← mul_assoc, one_div_mul_cancel hD, one_mul]

theorem arith2 (r n F : ℚ) (hr : 2 ≤ r) (hn : r + 1 ≤ n) (hF : F ≠ 0) :
    2 * (r * r - r) * (F / n * (1 / (r - 1) - 1 / (n - 1))) / F * (n * (n - 1)) =
      2 * r * (n - r) := by
  have h1 : r - 1 ≠ 0 := by intro h; linarith
  have h2 : n - 1 ≠ 0 := by intro h; linarith
  have h3 : n ≠ 0 := by intro h; linarith
  have hp : 1 / (r - 1) * (r - 1) = 1 := one_div_mul_cancel h1
  have hq : 1 / (n - 1) * (n - 1) = 1 := one_div_mul_cancel h2
  have hu : F / n * n = F := div_mul_cancel₀ F h3
  have hX : 2 * (r * r - r) * (F / n * (1 / (r - 1) - 1 / (n - 1))) * (n * (n - 1)) =
      2 * r * (n - r) * F := by
    linear_combination
      (2 * r * (n - 1) * (1 / (r - 1)) * (r - 1) -
        2 * r * (r - 1) * (1 / (n - 1)) * (n - 1)) * hu
        + 2 * r * (n - 1) * F * hp - 2 * r * (r - 1) * F * hq
  have hY : 2 * (r * r - r) * (F / n * (1 / (r - 1) - 1 / (n - 1))) / F * (n * (n - 1)) =
      2 * (r * r - r) * (F / n * (1 / (r - 1) - 1 / (n - 1))) * (n * (n - 1)) / F := by
    ring
  rw [hY, hX, mul_div_assoc, div_self hF, mul_one]

theorem key_id (x : ℚ) (hx : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    1 / ((x + 1) * (x + 1) - (x + 1)) = 1 / x - 1 / (x + 1) := by
  have e : (x + 1) * (x + 1) - (x + 1) = (x + 1) * x := by ring
  rw [e, div_sub_div _ _ hx hx1, div_eq_div_iff (mul_ne_zero hx1 hx) (mul_ne_zero hx hx1)]
  ring

theorem tele (r : ℕ) (hr : 2 ≤ r) : ∀ m : ℕ, r + 1 ≤ m →
    ∑ i ∈ Finset.Ico r m, (1 : ℚ) / ((i : ℚ) * (i : ℚ) - (i : ℚ)) =
      1 / ((r : ℚ) - 1) - 1 / ((m : ℚ) - 1) := by
  have hr2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.sum_Ico_succ_top (le_refl r), Finset.Ico_self, Finset.sum_empty, zero_add]
    have h := key_id ((r : ℚ) - 1) (by intro h; linarith) (by intro h; linarith)
    rw [sub_add_cancel] at h
    have e : ((r + 1 : ℕ) : ℚ) - 1 = (r : ℚ) := by push_cast; ring
    rw [e]
    exact h
  | succ m hm ih =>
    have hm2 : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (by omega : 3 ≤ m)
    rw [Finset.sum_Ico_succ_top (by omega : r ≤ m), ih]
    have h := key_id ((m : ℚ) - 1) (by intro h; linarith) (by intro h; linarith)
    rw [sub_add_cancel] at h
    have e : ((m + 1 : ℕ) : ℚ) - 1 = (m : ℚ) := by push_cast; ring
    rw [e, h]
    ring

/-! ### The probability of success of the threshold rule -/

theorem successProb_eq_cnt (s : Rule n) (goal : Finset (Fin n) → Prop) [DecidablePred goal] :
    successProb 1 goal s =
      (cnt (fun σ : Arrival n => goal (chosenRanks 1 s σ)) : ℚ) / (n.factorial : ℚ) := by
  unfold successProb
  rw [@cnt_eq _ _ (fun σ : Arrival n => goal (chosenRanks 1 s σ)) _]

theorem thr_prob (n r : ℕ) (hr : 2 ≤ r) (hrn : r < n) :
    successProb 1 (BestOrWorst n) (thr n r) * ((n : ℚ) * ((n : ℚ) - 1)) =
      2 * (r : ℚ) * ((n : ℚ) - (r : ℚ)) := by
  obtain ⟨R, rfl⟩ : ∃ R : Fin n, R.val = r := ⟨⟨r, hrn⟩, rfl⟩
  obtain ⟨v0, h0⟩ : ∃ v : Fin n, v.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨v1, h1⟩ : ∃ v : Fin n, v.val + 1 = n :=
    ⟨⟨n - 1, by omega⟩, by show n - 1 + 1 = n; omega⟩
  have hv : v0 ≠ v1 := by
    intro h
    rw [h] at h0
    omega
  have hterm : ∀ i ∈ (Finset.Ici R) ×ˢ (({v0, v1} : Finset (Fin n)) ×ˢ (Finset.Iio R).offDiag),
      (cnt (fun σ : Arrival n => σ i.1 = i.2.1 ∧ Q i.1 i.2.2.1 i.2.2.2 σ) : ℚ) =
        (n.factorial : ℚ) / (n : ℚ) *
          (1 / ((i.1.val : ℚ) * (i.1.val : ℚ) - (i.1.val : ℚ))) := by
    rintro ⟨t, v, p⟩ hi
    simp only [Finset.mem_product, Finset.mem_Ici, Finset.mem_offDiag, Finset.mem_Iio] at hi
    obtain ⟨hRt, -, haR, hbR, hab⟩ := hi
    have ht2 : 2 ≤ t.val := le_trans hr (Fin.le_def.mp hRt)
    have hp : p ∈ (Finset.Iio t).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_Iio.mpr (lt_of_lt_of_le haR hRt),
        Finset.mem_Iio.mpr (lt_of_lt_of_le hbR hRt), hab⟩
    exact arith1 t.val _ _ n n.factorial ht2 (by omega) (cnt_Q_eq t v ht2 p hp) (cnt_val t v)
  have hmap : ∑ t ∈ Finset.Ici R, (1 : ℚ) / ((t.val : ℚ) * (t.val : ℚ) - (t.val : ℚ)) =
      ∑ i ∈ Finset.Ico R.val n, (1 : ℚ) / ((i : ℚ) * (i : ℚ) - (i : ℚ)) := by
    rw [← Fin.map_valEmbedding_Ici]
    exact (Finset.sum_map (Finset.Ici R) Fin.valEmbedding
      (fun i : ℕ => (1 : ℚ) / ((i : ℚ) * (i : ℚ) - (i : ℚ)))).symm
  have hcast : ((R.val * R.val - R.val : ℕ) : ℚ) =
      (R.val : ℚ) * (R.val : ℚ) - (R.val : ℚ) := by
    rw [Nat.cast_sub (Nat.le_mul_self R.val), Nat.cast_mul]
  have hsum : ((∑ i ∈ (Finset.Ici R) ×ˢ (({v0, v1} : Finset (Fin n)) ×ˢ (Finset.Iio R).offDiag),
      cnt (fun σ : Arrival n => σ i.1 = i.2.1 ∧ Q i.1 i.2.2.1 i.2.2.2 σ) : ℕ) : ℚ) =
      2 * ((R.val : ℚ) * (R.val : ℚ) - (R.val : ℚ)) * ((n.factorial : ℚ) / (n : ℚ) *
        (1 / ((R.val : ℚ) - 1) - 1 / ((n : ℚ) - 1))) := by
    rw [Nat.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_product, Finset.card_pair hv, Finset.offDiag_card,
      Fin.card_Iio, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hmap, tele R.val hr n (by omega), Nat.cast_mul,
      hcast]
    norm_num
  have hs := successProb_eq_cnt (thr n R.val) (BestOrWorst n)
  rw [hs, cnt_win R v0 v1 hr h0 h1, hsum]
  exact arith2 (R.val : ℚ) (n : ℚ) (n.factorial : ℚ) (by exact_mod_cast hr)
    (by exact_mod_cast hrn) (by exact_mod_cast (Nat.factorial_pos n).ne')

/-! ### The half rule -/

theorem half_odd : ∀ m : ℕ, successProb 1 (BestOrWorst (2 * m + 1)) (halfRule (2 * m + 1)) =
    ((m : ℚ) + 1) / (2 * (m : ℚ) + 1)
  | 0 => by
    have h : successProb 1 (BestOrWorst 1) (halfRule 1) = 1 := by decide +kernel
    show successProb 1 (BestOrWorst 1) (halfRule 1) = _
    rw [h]
    norm_num
  | 1 => by
    have h : successProb 1 (BestOrWorst 3) (halfRule 3) = 2 / 3 := by decide +kernel
    show successProb 1 (BestOrWorst 3) (halfRule 3) = _
    rw [h]
    norm_num
  | m + 2 => by
    have hrr : (2 * (m + 2) + 1) / 2 = m + 2 := by omega
    have e : halfRule (2 * (m + 2) + 1) = thr (2 * (m + 2) + 1) (m + 2) := by
      show thr (2 * (m + 2) + 1) ((2 * (m + 2) + 1) / 2) = _
      rw [hrr]
    have h := thr_prob (2 * (m + 2) + 1) (m + 2) (by omega) (by omega)
    rw [e]
    push_cast at h ⊢
    refine (eq_div_iff ?_).mpr ?_
    · positivity
    · have hM : (2 : ℚ) * ((m : ℚ) + 2) ≠ 0 := by positivity
      apply mul_right_cancel₀ hM
      linear_combination h

theorem half_even : ∀ m : ℕ, successProb 1 (BestOrWorst (2 * m + 2)) (halfRule (2 * m + 2)) =
    ((m : ℚ) + 1) / (2 * (m : ℚ) + 1)
  | 0 => by
    have h : successProb 1 (BestOrWorst 2) (halfRule 2) = 1 := by decide +kernel
    show successProb 1 (BestOrWorst 2) (halfRule 2) = _
    rw [h]
    norm_num
  | m + 1 => by
    have hrr : (2 * (m + 1) + 2) / 2 = m + 2 := by omega
    have e : halfRule (2 * (m + 1) + 2) = thr (2 * (m + 1) + 2) (m + 2) := by
      show thr (2 * (m + 1) + 2) ((2 * (m + 1) + 2) / 2) = _
      rw [hrr]
    have h := thr_prob (2 * (m + 1) + 2) (m + 2) (by omega) (by omega)
    rw [e]
    push_cast at h ⊢
    refine (eq_div_iff ?_).mpr ?_
    · positivity
    · have hM : (2 : ℚ) * ((m : ℚ) + 1) + 2 ≠ 0 := by positivity
      apply mul_right_cancel₀ hM
      linear_combination h

end OMA.H_mo_81423_R1_H1

theorem OMA.solution : OMA.R_mo_81423_R1.H1 := by
  unfold OMA.R_mo_81423_R1.H1
  exact ⟨fun n _ => OMA.H_mo_81423_R1_H1.adapted_halfRule n,
    fun m => ⟨OMA.H_mo_81423_R1_H1.half_odd m, OMA.H_mo_81423_R1_H1.half_even m⟩⟩
