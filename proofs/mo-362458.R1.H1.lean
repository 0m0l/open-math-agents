import OMAReductions.R_mo_362458_R1

open OMA.S_mo_362458
open Finset

namespace CyclicWalkPrimeConstant

-- Credit: @bigdegenenergy, for counting the accepting phases in complete cycles.

private def phase {r : ℕ} (hr : 0 < r) (t : ℕ) : Fin r :=
  ⟨t % r, Nat.mod_lt _ hr⟩

private def zeroPhase {r : ℕ} (hr : 0 < r) : Fin r := ⟨0, hr⟩

private theorem phase_of_dvd {r t : ℕ} (hr : 0 < r) (h : r ∣ t) :
    phase hr t = zeroPhase hr := by
  apply Fin.ext
  exact Nat.mod_eq_zero_of_dvd h

private def hits {r : ℕ} (hr : 0 < r) (f : Fin r → Bool) (t : ℕ) : ℕ :=
  ∑ j ∈ range t, if f (phase hr (j + 1)) = true then 1 else 0

private def accepts {r : ℕ} (f : Fin r → Bool) : Finset (Fin r) :=
  univ.filter (fun i => f i = true)

private theorem hits_succ {r : ℕ} (hr : 0 < r) (f : Fin r → Bool) (t : ℕ) :
    hits hr f (t + 1) = hits hr f t + (if f (phase hr (t + 1)) = true then 1 else 0) := by
  exact sum_range_succ _ _

private theorem hits_period {r : ℕ} (hr : 0 < r) (f : Fin r → Bool) :
    hits hr f r = (accepts f).card := by
  let g : ℕ → ℕ := fun j => if f (phase hr j) = true then 1 else 0
  have hg : g r = g 0 := by
    dsimp only [g]
    rw [phase_of_dvd hr (dvd_refl r), phase_of_dvd hr (dvd_zero r)]
  have h := (sum_range_succ' g r).symm.trans (sum_range_succ g r)
  rw [hg] at h
  have hsum : hits hr f r = ∑ j ∈ range r, g j := Nat.add_right_cancel h
  rw [hsum, ← Fin.sum_univ_eq_sum_range]
  have hval (i : Fin r) : phase hr i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [g, hval]
  simpa only [accepts, Nat.cast_id] using
    (Finset.natCast_card_filter (R := ℕ) (fun i => f i = true) univ).symm

private theorem hits_cycles {r : ℕ} (hr : 0 < r) (f : Fin r → Bool) (m : ℕ) :
    hits hr f (m * r) = m * (accepts f).card := by
  induction m with
  | zero => simp [hits]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← ih, ← hits_period hr f]
    unfold hits
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro j _
    have hp : phase hr (m * r + j + 1) = phase hr (j + 1) := by
      apply Fin.ext
      change (m * r + j + 1) % r = (j + 1) % r
      rw [Nat.add_assoc, Nat.add_mod]
      simp
    rw [hp]

private theorem read_eq_min {n r : ℕ} (hr : 0 < r) (hash : HashTable r) (b : Bool) (t : ℕ) :
    numRead (fun _ : Fin n => b) hr hash t = min n (hits hr (fun i => hash i b) t) := by
  induction t with
  | zero => simp [numRead, hits]
  | succ t ih =>
    let H := hits hr (fun i => hash i b) t
    have h := hits_succ hr (fun i => hash i b) t
    rw [h]
    by_cases ht : H < n
    · have hi : numRead (fun _ : Fin n => b) hr hash t < n := by
        rw [ih, min_eq_right (le_of_lt ht)]
        exact ht
      rw [numRead, dif_pos hi]
      let k := numRead (fun _ : Fin n => b) hr hash t
      change (if hash (phase hr (t + 1)) b = true then k + 1 else k) =
        min n (H + if hash (phase hr (t + 1)) b = true then 1 else 0)
      have hk : k = H := ih.trans (min_eq_right (le_of_lt ht))
      rw [hk]
      by_cases ha : hash (phase hr (t + 1)) b = true
      · simp only [if_pos ha, min_eq_right (show H + 1 ≤ n by omega)]
      · simp only [if_neg ha, add_zero, min_eq_right (le_of_lt ht)]
    · have hn : n ≤ H := Nat.le_of_not_gt ht
      have hi : ¬ numRead (fun _ : Fin n => b) hr hash t < n := by
        rw [ih, min_eq_left hn]
        exact lt_irrefl n
      rw [numRead, dif_neg hi, ih, min_eq_left hn]
      exact (min_eq_left (le_trans hn (Nat.le_add_right _ _))).symm

private theorem finish_iff {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (hash : HashTable r) (b : Bool) :
    Finishes (fun _ : Fin n => b) hr hash ↔ (fun i => hash i b) ≠ fun _ => false := by
  let f : Fin r → Bool := fun i => hash i b
  change (∃ t, numRead (fun _ : Fin n => b) hr hash t = n) ↔ f ≠ (fun _ => false)
  simp only [read_eq_min]
  change (∃ t, min n (hits hr f t) = n) ↔ f ≠ (fun _ => false)
  constructor
  · rintro ⟨t, ht⟩ hf
    rw [hf] at ht
    simp [hits] at ht
    omega
  · intro hf
    have hk : 1 ≤ (accepts f).card := by
      by_contra! h
      have hz : (accepts f).card = 0 := by omega
      have hx := Finset.card_filter_eq_zero_iff.mp hz
      apply hf
      funext i
      have hi := hx i (mem_univ i)
      cases hi' : f i <;> simp_all
    refine ⟨n * r, min_eq_left ?_⟩
    rw [hits_cycles]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hk

private def onlyZero {r : ℕ} (hr : 0 < r) (i : Fin r) : Bool :=
  decide (i = zeroPhase hr)

private theorem aligned_iff {n r : ℕ} (hp : n.Prime) (hr : 0 < r) (hrn : r < n)
    (hash : HashTable r) (b : Bool) :
    AlignedFinish (fun _ : Fin n => b) hr hash ↔ (fun i => hash i b) = onlyZero hr := by
  let f : Fin r → Bool := fun i => hash i b
  unfold AlignedFinish
  simp only [read_eq_min]
  change (∃ t, min n (hits hr f t) < n ∧ min n (hits hr f (t + 1)) = n ∧ r ∣ t + 1) ↔
    f = onlyZero hr
  constructor
  · rintro ⟨t, ht, ht', hd⟩
    have hlt : hits hr f t < n := by omega
    have hge : n ≤ hits hr f (t + 1) := by omega
    have hs := hits_succ hr f t
    rw [phase_of_dvd hr hd] at hs
    have hf : f (zeroPhase hr) = true := by
      by_contra h
      simp only [if_neg h, add_zero] at hs
      omega
    have he : hits hr f (t + 1) = n := by
      simp only [if_pos hf] at hs
      omega
    obtain ⟨m, hm⟩ := hd
    rw [hm, mul_comm r m, hits_cycles hr f] at he
    have hk : (accepts f).card = 1 := by
      by_contra h
      have hle : (accepts f).card ≤ r := by
        simpa [accepts] using card_filter_le (s := (univ : Finset (Fin r)))
          (p := fun i => f i = true)
      exact Nat.not_prime_of_dvd_of_ne ⟨m, by rw [mul_comm]; exact he.symm⟩ h (by omega) hp
    have hmem : zeroPhase hr ∈ accepts f := by simp [accepts, hf]
    have hset : accepts f = {zeroPhase hr} := by
      symm
      apply eq_of_subset_of_card_le
      · simpa only [singleton_subset_iff] using hmem
      · simp [hk]
    funext i
    have hi : f i = true ↔ i = zeroPhase hr := by
      simpa only [accepts, mem_filter, mem_univ, true_and, mem_singleton] using
        (show i ∈ accepts f ↔ i ∈ ({zeroPhase hr} : Finset (Fin r)) by rw [hset])
    by_cases h : i = zeroPhase hr
    · simp [onlyZero, h, hf]
    · have hfalse : f i = false := by
        cases hb : f i
        · rfl
        · exact (h (hi.mp hb)).elim
      simp [onlyZero, h, hfalse]
  · intro hf
    have hk : (accepts f).card = 1 := by
      have hset : accepts f = {zeroPhase hr} := by
        ext i
        simp [accepts, hf, onlyZero]
      rw [hset, card_singleton]
    have hpos : 0 < n * r := Nat.mul_pos hp.pos hr
    let t := n * r - 1
    have ht : t + 1 = n * r := by dsimp [t]; omega
    have hd : r ∣ t + 1 := ht ▸ (dvd_mul_left r n)
    have hnow : hits hr f (t + 1) = n := by rw [ht, hits_cycles, hk, mul_one]
    have hlast : hits hr f (t + 1) = hits hr f t + 1 := by
      rw [hits_succ, phase_of_dvd hr hd, hf]
      simp [onlyZero]
    exact ⟨t, by omega, by simp [hnow], hd⟩

private def splitTable {r : ℕ} (b : Bool) : HashTable r ≃ (Fin r → Bool) × (Fin r → Bool) where
  toFun h := (fun i => h i b, fun i => h i (!b))
  invFun p i x := if x = b then p.1 i else p.2 i
  left_inv h := by funext i x; cases b <;> cases x <;> rfl
  right_inv p := by cases b <;> rfl

private theorem eventProbability_column {r : ℕ} (b : Bool) (P : (Fin r → Bool) → Prop)
    [DecidablePred P] :
    eventProbability (fun h : HashTable r => P (fun i => h i b)) =
      ((univ.filter P).card : ℝ) / (2 : ℝ) ^ r := by
  classical
  let E : HashTable r → Prop := fun h => P (fun i => h i b)
  let e : { h // E h } ≃ { f // P f } × (Fin r → Bool) := {
    toFun := fun h => (⟨fun i => h.val i b, h.property⟩, fun i => h.val i (!b))
    invFun := fun p => ⟨(splitTable b).symm (p.1.val, p.2), by
      change P (fun i => if b = b then p.1.val i else p.2 i)
      simpa using p.1.property⟩
    left_inv := fun h => Subtype.ext ((splitTable b).left_inv h.val)
    right_inv := by
      intro p
      apply Prod.ext
      · apply Subtype.ext
        exact congrArg Prod.fst ((splitTable b).right_inv (p.1.val, p.2))
      · change ((splitTable b) ((splitTable b).symm (p.1.val, p.2))).2 = p.2
        rw [Equiv.apply_symm_apply] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, @Fintype.card_subtype _ _ E _ (Classical.decPred E),
    Fintype.card_subtype P] at hcard
  have htot := Fintype.card_congr (splitTable (r := r) b)
  rw [Fintype.card_prod] at htot
  have hc : Fintype.card (Fin r → Bool) = 2 ^ r := by simp
  change eventProbability E = _
  unfold eventProbability
  rw [hcard, htot, hc, Nat.cast_mul, Nat.cast_mul]
  norm_num only [Nat.cast_pow, Nat.cast_ofNat]
  have hne : (2 : ℝ) ^ r ≠ 0 := by positivity
  field_simp

private theorem filter_eq_card {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (univ.filter (fun x => x = a)).card = 1 := by
  have he : univ.filter (fun x => x = a) = {a} := by ext x; simp
  rw [he, card_singleton]

private theorem filter_ne_card {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (univ.filter (fun x => x ≠ a)).card = Fintype.card α - 1 := by
  have he : univ.filter (fun x => x ≠ a) = (univ.filter (fun x => x = a))ᶜ := by
    ext x
    simp
  rw [he, card_compl, filter_eq_card]

end CyclicWalkPrimeConstant

open CyclicWalkPrimeConstant in
theorem OMA.solution : OMA.R_mo_362458_R1.H1 := by
  classical
  intro n r hr b hp hrn
  dsimp only
  have hF : Finishes (fun _ : Fin n => b) hr =
      (fun hash : HashTable r => (fun i => hash i b) ≠ fun _ => false) := by
    funext hash
    exact propext (finish_iff hp.pos hr hash b)
  have hA : AlignedFinish (fun _ : Fin n => b) hr =
      (fun hash : HashTable r => (fun i => hash i b) = onlyZero hr) := by
    funext hash
    exact propext (aligned_iff hp hr hrn hash b)
  rw [hF, hA, eventProbability_column b (fun f => f ≠ fun _ => false),
    eventProbability_column b (fun f => f = onlyZero hr), filter_ne_card, filter_eq_card]
  have hc : Fintype.card (Fin r → Bool) = 2 ^ r := by simp
  have hlt : 1 < (2 : ℝ) ^ r := one_lt_pow₀ (by norm_num) hr.ne'
  have hle : 1 ≤ (2 : ℕ) ^ r := Nat.one_le_pow' r 1
  rw [hc, Nat.cast_sub hle]
  norm_num only [Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · exact div_pos (sub_pos.mpr hlt) (by positivity)
  · have hne : (2 : ℝ) ^ r - 1 ≠ 0 := (sub_pos.mpr hlt).ne'
    have hpow : (2 : ℝ) ^ r ≠ 0 := by positivity
    field_simp
