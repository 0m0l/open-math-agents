import OMAReductions.R_oeis_a003075_R1_H2_R1_H4_R1

-- Step oeis-a003075.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a003075.R1.H2.R1.H4.R1
-- Credit: @longvvy
-- H1 := minSize 15 + 4 ≤ minSize 16
-- Proof of Van Voorhis's (1972) lower bound S(n + 1) ≥ S(n) + ⌈log₂(n + 1)⌉ at n = 15,
-- via Knuth's standardization lemma and the 2^(-d) potential along minimum-element traces.

namespace VanVoorhis15

open OMA.S_oeis_a003075

/-! ### Part 1: Existence of a sorting network on `n` wires (selection sort network) -/

private def maxToEnd (n : ℕ) : List (Fin (n + 1) × Fin (n + 1)) :=
  (List.finRange n).map fun k => (k.castSucc, Fin.last n)

private def embedNet {n : ℕ} (L : List (Fin n × Fin n)) : List (Fin (n + 1) × Fin (n + 1)) :=
  L.map fun c => (c.1.castSucc, c.2.castSucc)

private def selectionNet : (n : ℕ) → List (Fin n × Fin n)
  | 0 => []
  | n + 1 => maxToEnd n ++ embedNet (selectionNet n)

private lemma comparator_preserves_le_bound {n : ℕ} (c : Fin n × Fin n) (v : Fin n → ℕ)
    (M : ℕ) (hM : ∀ k, v k ≤ M) : ∀ k, comparator c v k ≤ M := by
  intro k
  unfold comparator
  split_ifs
  · exact le_trans (min_le_left _ _) (hM c.1)
  · exact max_le (hM c.1) (hM c.2)
  · exact hM k

private lemma run_append {n : ℕ} (L₁ L₂ : List (Fin n × Fin n)) (v : Fin n → ℕ) :
    run (L₁ ++ L₂) v = run L₂ (run L₁ v) := by
  simp [run, List.foldl_append]

private lemma run_cons {n : ℕ} (c : Fin n × Fin n) (L : List (Fin n × Fin n)) (v : Fin n → ℕ) :
    run (c :: L) v = run L (comparator c v) := rfl

private lemma run_maxToEnd_aux {n : ℕ} (ks : List (Fin n)) (v : Fin (n + 1) → ℕ) :
    (∀ k ∈ ks, run (ks.map fun j => (j.castSucc, Fin.last n)) v k.castSucc ≤
      run (ks.map fun j => (j.castSucc, Fin.last n)) v (Fin.last n)) ∧
    (∀ k : Fin n, v k.castSucc ≤ v (Fin.last n) →
      run (ks.map fun j => (j.castSucc, Fin.last n)) v k.castSucc ≤
      run (ks.map fun j => (j.castSucc, Fin.last n)) v (Fin.last n)) ∧
    v (Fin.last n) ≤ run (ks.map fun j => (j.castSucc, Fin.last n)) v (Fin.last n) := by
  induction ks generalizing v with
  | nil =>
    refine ⟨by simp, fun k hk => hk, le_rfl⟩
  | cons a rest ih =>
    simp only [List.map_cons, run_cons]
    let v' := comparator (a.castSucc, Fin.last n) v
    have h_last_ge : v (Fin.last n) ≤ v' (Fin.last n) := by
      have hne : Fin.last n ≠ a.castSucc := (Fin.castSucc_lt_last a).ne'
      simp [v', comparator, hne]
    have h_a_le : v' a.castSucc ≤ v' (Fin.last n) := by
      have hne : Fin.last n ≠ a.castSucc := (Fin.castSucc_lt_last a).ne'
      simp [v', comparator, hne]
    have h_prev : ∀ k : Fin n, v k.castSucc ≤ v (Fin.last n) → v' k.castSucc ≤ v' (Fin.last n) := by
      intro k hk
      by_cases hka : k = a
      · subst hka; exact h_a_le
      · have hne1 : k.castSucc ≠ a.castSucc := fun h => hka (Fin.castSucc_injective n h)
        have hne2 : k.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last k).ne
        have hval : v' k.castSucc = v k.castSucc := by simp [v', comparator, hne1, hne2]
        rw [hval]
        exact le_trans hk h_last_ge
    obtain ⟨ih1, ih2, ih3⟩ := ih v'
    refine ⟨?_, ?_, le_trans h_last_ge ih3⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hmem
      · exact ih2 k h_a_le
      · exact ih1 k hmem
    · intro k hk
      exact ih2 k (h_prev k hk)

private lemma run_embedNet {n : ℕ} (L : List (Fin n × Fin n)) (v : Fin (n + 1) → ℕ) :
    (∀ k : Fin n, run (embedNet L) v k.castSucc = run L (fun j => v j.castSucc) k) ∧
    run (embedNet L) v (Fin.last n) = v (Fin.last n) := by
  induction L generalizing v with
  | nil => simp [embedNet, run]
  | cons c rest ih =>
    rw [show embedNet (c :: rest) = (c.1.castSucc, c.2.castSucc) :: embedNet rest from rfl,
      run_cons, run_cons]
    have hstep_cast : ∀ k : Fin n,
        comparator (c.1.castSucc, c.2.castSucc) v k.castSucc =
          comparator c (fun j => v j.castSucc) k := by
      intro k
      unfold comparator
      by_cases h1 : k = c.1
      · subst h1; simp
      · have h1' : k.castSucc ≠ c.1.castSucc := fun h => h1 (Fin.castSucc_injective n h)
        by_cases h2 : k = c.2
        · subst h2; simp [h1, h1']
        · have h2' : k.castSucc ≠ c.2.castSucc := fun h => h2 (Fin.castSucc_injective n h)
          simp [h1, h1', h2, h2']
    have hstep_last : comparator (c.1.castSucc, c.2.castSucc) v (Fin.last n) = v (Fin.last n) := by
      have h1 : Fin.last n ≠ c.1.castSucc := (Fin.castSucc_lt_last c.1).ne'
      have h2 : Fin.last n ≠ c.2.castSucc := (Fin.castSucc_lt_last c.2).ne'
      simp [comparator, h1, h2]
    obtain ⟨ih1, ih2⟩ := ih (comparator (c.1.castSucc, c.2.castSucc) v)
    constructor
    · intro k
      rw [ih1 k]
      congr 1
      funext j
      exact hstep_cast j
    · rw [ih2, hstep_last]

private lemma run_preserves_le_bound {n : ℕ} (L : List (Fin n × Fin n)) (v : Fin n → ℕ)
    (M : ℕ) (hM : ∀ k, v k ≤ M) : ∀ k, run L v k ≤ M := by
  induction L generalizing v with
  | nil => exact hM
  | cons c rest ih =>
    exact ih (comparator c v) (comparator_preserves_le_bound c v M hM)

private lemma selectionNet_isSortingNetwork (n : ℕ) : IsSortingNetwork (selectionNet n) := by
  induction n with
  | zero =>
    refine ⟨by simp [selectionNet], fun v i j _ => Fin.elim0 i⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [selectionNet, List.mem_append] at hc
      rcases hc with h1 | h2
      · simp only [maxToEnd, List.mem_map] at h1
        rcases h1 with ⟨k, _, rfl⟩
        exact Fin.castSucc_lt_last k
      · simp only [embedNet, List.mem_map] at h2
        rcases h2 with ⟨c', hc', rfl⟩
        exact Fin.castSucc_lt_castSucc_iff.mpr (ih.1 c' hc')
    · intro v
      simp only [selectionNet, run_append]
      let w := run (maxToEnd n) v
      have hw_max : ∀ k : Fin n, w k.castSucc ≤ w (Fin.last n) := by
        intro k
        exact (run_maxToEnd_aux (List.finRange n) v).1 k (List.mem_finRange k)
      obtain ⟨hemb_cast, hemb_last⟩ := run_embedNet (selectionNet n) w
      have hmono_init : Monotone (run (selectionNet n) (fun j => w j.castSucc)) :=
        ih.2 (fun j => w j.castSucc)
      have hbound_init : ∀ k : Fin n, run (selectionNet n) (fun j => w j.castSucc) k ≤ w (Fin.last n) :=
        run_preserves_le_bound (selectionNet n) (fun j => w j.castSucc) (w (Fin.last n)) hw_max
      intro i j
      refine Fin.lastCases (fun hij => ?_) (fun i' hij => ?_) i
      · have hj : j = Fin.last n := le_antisymm (Fin.le_last j) hij
        subst hj; exact le_rfl
      · revert hij
        refine Fin.lastCases (fun _ => ?_) (fun j' hij => ?_) j
        · rw [hemb_cast i', hemb_last]
          exact hbound_init i'
        · rw [hemb_cast i', hemb_cast j']
          exact hmono_init (Fin.castSucc_le_castSucc_iff.mp hij)

/-! ### Part 2: Knuth's Standardization Theorem for General Comparator Networks -/

private def mapNet {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Fin n × Fin n)) :
    List (Fin n × Fin n) :=
  L.map fun c => (σ c.1, σ c.2)

private lemma comparator_conj {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n × Fin n)
    (v : Fin n → ℕ) :
    comparator (σ c.1, σ c.2) v ∘ σ = comparator c (v ∘ σ) := by
  funext k
  simp only [Function.comp_apply, comparator]
  by_cases h1 : k = c.1
  · subst h1; simp
  · have h1' : σ k ≠ σ c.1 := fun h => h1 (σ.injective h)
    by_cases h2 : k = c.2
    · subst h2; simp [h1, h1']
    · have h2' : σ k ≠ σ c.2 := fun h => h2 (σ.injective h)
      simp [h1, h1', h2, h2']

private lemma run_mapNet {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Fin n × Fin n))
    (v : Fin n → ℕ) :
    run (mapNet σ L) v ∘ σ = run L (v ∘ σ) := by
  induction L generalizing v with
  | nil => rfl
  | cons c rest ih =>
    rw [show mapNet σ (c :: rest) = (σ c.1, σ c.2) :: mapNet σ rest from rfl, run_cons, run_cons]
    rw [ih, comparator_conj]

private lemma comparator_self {n : ℕ} (a : Fin n) (v : Fin n → ℕ) :
    comparator (a, a) v = v := by
  funext k
  unfold comparator
  split_ifs with h1 <;> simp_all

private lemma comparator_swap_pair {n : ℕ} (a b : Fin n) (v : Fin n → ℕ) :
    comparator (a, b) v = comparator (b, a) v ∘ Equiv.swap a b := by
  funext k
  simp only [Function.comp_apply, comparator]
  by_cases hka : k = a
  · subst hka
    by_cases hab : k = b
    · subst hab; simp
    · simp [Equiv.swap_apply_left, min_comm]
  · by_cases hkb : k = b
    · subst hkb
      simp [Equiv.swap_apply_right, hka, Ne.symm hka, max_comm]
    · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb]

private lemma standardize_aux {n : ℕ} : ∀ (m : ℕ) (L : List (Fin n × Fin n)), L.length = m →
    ∃ (S : List (Fin n × Fin n)) (ρ : Equiv.Perm (Fin n)),
      (∀ c ∈ S, c.1 < c.2) ∧ S.length ≤ L.length ∧
      ∀ v, run L v = run S v ∘ ρ
  | 0, [], _ => ⟨[], Equiv.refl _, by simp, le_rfl, fun _ => rfl⟩
  | m + 1, (a, b) :: rest, hlen => by
    have hrest : rest.length = m := by simpa using hlen
    rcases lt_trichotomy a b with hab | rfl | hba
    · obtain ⟨S', ρ, hstd, hle, hrun⟩ := standardize_aux m rest hrest
      refine ⟨(a, b) :: S', ρ, ?_, by simp; omega, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hab
        · exact hstd c hc'
      · intro v
        simp only [run_cons]
        exact hrun (comparator (a, b) v)
    · obtain ⟨S', ρ, hstd, hle, hrun⟩ := standardize_aux m rest hrest
      refine ⟨S', ρ, hstd, by simp; omega, ?_⟩
      · intro v
        simp only [run_cons, comparator_self]
        exact hrun v
    · let τ : Equiv.Perm (Fin n) := Equiv.swap a b
      have hmaplen : (mapNet τ rest).length = m := by simp [mapNet, hrest]
      obtain ⟨S', ρ', hstd, hle, hrun⟩ := standardize_aux m (mapNet τ rest) hmaplen
      refine ⟨(b, a) :: S', τ.trans ρ', ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hba
        · exact hstd c hc'
      · simp only [List.length_cons, mapNet, List.length_map] at hle ⊢
        omega
      · intro v
        simp only [run_cons]
        rw [comparator_swap_pair a b v, ← run_mapNet τ rest (comparator (b, a) v),
            hrun (comparator (b, a) v)]
        rfl

private lemma comparator_of_monotone {n : ℕ} (c : Fin n × Fin n) (hc : c.1 < c.2)
    (v : Fin n → ℕ) (hv : Monotone v) : comparator c v = v := by
  funext k
  unfold comparator
  have hle : v c.1 ≤ v c.2 := hv hc.le
  split_ifs with h1 h2
  · subst h1; exact min_eq_left hle
  · subst h2; exact max_eq_right hle
  · rfl

private lemma run_of_monotone {n : ℕ} (S : List (Fin n × Fin n)) (hstd : ∀ c ∈ S, c.1 < c.2)
    (v : Fin n → ℕ) (hv : Monotone v) : run S v = v := by
  induction S with
  | nil => rfl
  | cons c rest ih =>
    simp only [run_cons]
    rw [comparator_of_monotone c (hstd c (List.mem_cons_self ..)) v hv]
    exact ih (fun c' hc' => hstd c' (List.mem_cons_of_mem c hc'))

private lemma monotone_perm_eq_refl {n : ℕ} (σ : Equiv.Perm (Fin n)) (hmono : Monotone σ) :
    σ = Equiv.refl (Fin n) := by
  have hstrict : StrictMono σ := hmono.strictMono_of_injective σ.injective
  have hge : ∀ i : Fin n, i.val ≤ (σ i).val := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ m ihm =>
      have hm : m < n := Nat.lt_of_succ_lt hk
      have h1 : m ≤ (σ ⟨m, hm⟩).val := ihm hm
      have h2 : (σ ⟨m, hm⟩).val < (σ ⟨m + 1, hk⟩).val :=
        hstrict (show (⟨m, hm⟩ : Fin n) < ⟨m + 1, hk⟩ by simp)
      change m + 1 ≤ (σ ⟨m + 1, hk⟩).val
      omega
  have hsum : ∑ i : Fin n, (σ i).val = ∑ i : Fin n, i.val :=
    Equiv.sum_comp σ (fun i : Fin n => i.val)
  have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)), i.val = (σ i).val := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j, _, hjne⟩ := hnot
    have hjlt : j.val < (σ j).val := lt_of_le_of_ne (hge j) hjne
    have hlt : ∑ i ∈ (Finset.univ : Finset (Fin n)), i.val <
        ∑ i ∈ (Finset.univ : Finset (Fin n)), (σ i).val :=
      Finset.sum_lt_sum (fun i _ => hge i) ⟨j, Finset.mem_univ j, hjlt⟩
    omega
  ext i
  exact (heq i (Finset.mem_univ i)).symm

private lemma standardize_sorting {n : ℕ} (G : List (Fin n × Fin n))
    (π : Equiv.Perm (Fin n)) (hsort : ∀ v : Fin n → ℕ, Monotone (run G v ∘ π)) :
    ∃ S : List (Fin n × Fin n), IsSortingNetwork S ∧ S.length ≤ G.length := by
  obtain ⟨S, ρ, hstd, hlen, hrun⟩ := standardize_aux G.length G rfl
  let σ : Equiv.Perm (Fin n) := π.trans ρ
  have hSsort : ∀ v : Fin n → ℕ, Monotone (run S v ∘ σ) := by
    intro v
    have h := hsort v
    rw [hrun v] at h
    exact h
  let v₀ : Fin n → ℕ := fun k => k.val
  have hv₀ : Monotone v₀ := fun _ _ h => h
  have hrun₀ : run S v₀ = v₀ := run_of_monotone S hstd v₀ hv₀
  have hσmono : Monotone σ := by
    intro i j hij
    have h := hSsort v₀ hij
    simp only [Function.comp_apply, hrun₀, v₀] at h
    exact h
  have hσ1 : σ = Equiv.refl (Fin n) := monotone_perm_eq_refl σ hσmono
  refine ⟨S, ⟨hstd, ?_⟩, hlen⟩
  intro v
  simpa [hσ1] using hSsort v

/-! ### Part 3: Minimum-element trace and wire deletion -/

private def traceStep {N : ℕ} (p : Fin N) (c : Fin N × Fin N) : Fin N :=
  if p = c.1 ∨ p = c.2 then c.1 else p

private def tracePos {N : ℕ} : List (Fin N × Fin N) → Fin N → Fin N
  | [], p => p
  | c :: rest, p => tracePos rest (traceStep p c)

private def traceCount {N : ℕ} : List (Fin N × Fin N) → Fin N → ℕ
  | [], _ => 0
  | c :: rest, p =>
      (if p = c.1 ∨ p = c.2 then 1 else 0) + traceCount rest (traceStep p c)

private lemma tracePos_append {N : ℕ} (L₁ L₂ : List (Fin N × Fin N)) (p : Fin N) :
    tracePos (L₁ ++ L₂) p = tracePos L₂ (tracePos L₁ p) := by
  induction L₁ generalizing p with
  | nil => rfl
  | cons c rest ih => simp [tracePos, ih]

private lemma traceCount_append {N : ℕ} (L₁ L₂ : List (Fin N × Fin N)) (p : Fin N) :
    traceCount (L₁ ++ L₂) p = traceCount L₁ p + traceCount L₂ (tracePos L₁ p) := by
  induction L₁ generalizing p with
  | nil => simp [traceCount, tracePos]
  | cons c rest ih =>
    simp only [List.cons_append, traceCount, tracePos, ih]
    omega

private def liftVec {n : ℕ} (u : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cases 0 (fun k => u k + 1)

private lemma liftVec_zero {n : ℕ} (u : Fin n → ℕ) : liftVec u 0 = 0 := rfl

private lemma liftVec_succ {n : ℕ} (u : Fin n → ℕ) (k : Fin n) :
    liftVec u k.succ = u k + 1 := rfl

private lemma liftVec_eq_zero_iff {n : ℕ} (u : Fin n → ℕ) (x : Fin (n + 1)) :
    liftVec u x = 0 ↔ x = 0 := by
  refine Fin.cases (by simp [liftVec]) (fun k => ?_) x
  simp [liftVec]

private lemma delete_min_wire {n : ℕ} :
    ∀ (L : List (Fin (n + 1) × Fin (n + 1))) (π : Equiv.Perm (Fin (n + 1))),
      (∀ c ∈ L, c.1 < c.2) →
      ∃ (G : List (Fin n × Fin n)) (π_end : Equiv.Perm (Fin (n + 1))),
        G.length + traceCount L (π 0) = L.length ∧
        π_end 0 = tracePos L (π 0) ∧
        ∀ u : Fin n → ℕ, run L (liftVec u ∘ π.symm) = liftVec (run G u) ∘ π_end.symm
  | [], π, _ => ⟨[], π, by simp [traceCount], rfl, fun _ => rfl⟩
  | (i, j) :: rest, π, hstd => by
    have hij : i < j := hstd (i, j) (List.mem_cons_self ..)
    have hrest : ∀ c ∈ rest, c.1 < c.2 := fun c hc => hstd c (List.mem_cons_of_mem _ hc)
    by_cases hi : π 0 = i
    · obtain ⟨G, π_end, hlen, hpos, hsim⟩ := delete_min_wire rest π hrest
      have hstep : ∀ u : Fin n → ℕ, comparator (i, j) (liftVec u ∘ π.symm) = liftVec u ∘ π.symm := by
        intro u
        funext k
        simp only [comparator, Function.comp_apply]
        have hvi : liftVec u (π.symm i) = 0 := by
          rw [← hi, Equiv.symm_apply_apply]; rfl
        by_cases hki : k = i
        · subst hki; simp [hvi]
        · by_cases hkj : k = j
          · subst hkj; simp [hvi, hki]
          · simp [hki, hkj]
      refine ⟨G, π_end, ?_, ?_, ?_⟩
      · simp only [traceCount, traceStep, hi, true_or, ↓reduceIte, List.length_cons]
        rw [hi] at hlen; omega
      · simp only [tracePos, traceStep, hi, true_or, ↓reduceIte]
        rw [hi] at hpos; exact hpos
      · intro u
        simp only [run_cons, hstep u]
        exact hsim u
    · by_cases hj : π 0 = j
      · let π' : Equiv.Perm (Fin (n + 1)) := π.trans (Equiv.swap i j)
        have hπ'0 : π' 0 = i := by simp [π', hj]
        obtain ⟨G, π_end, hlen, hpos, hsim⟩ := delete_min_wire rest π' hrest
        have hstep : ∀ u : Fin n → ℕ,
            comparator (i, j) (liftVec u ∘ π.symm) = liftVec u ∘ π'.symm := by
          intro u
          funext k
          simp only [comparator, Function.comp_apply, π', Equiv.symm_trans_apply,
            Equiv.symm_swap]
          have hvj : liftVec u (π.symm j) = 0 := by
            rw [← hj, Equiv.symm_apply_apply]; rfl
          by_cases hki : k = i
          · subst hki
            simp [hvj, Equiv.swap_apply_left]
          · by_cases hkj : k = j
            · subst hkj
              simp [hvj, hki, Equiv.swap_apply_right]
            · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
        refine ⟨G, π_end, ?_, ?_, ?_⟩
        · simp only [traceCount, traceStep, hj, or_true, ↓reduceIte, List.length_cons]
          rw [hπ'0] at hlen; omega
        · simp only [tracePos, traceStep, hj, or_true, ↓reduceIte]
          rw [hπ'0] at hpos; exact hpos
        · intro u
          simp only [run_cons, hstep u]
          exact hsim u
      · have ha0 : π.symm i ≠ 0 := fun h => hi (by simpa using congrArg π h.symm)
        have hb0 : π.symm j ≠ 0 := fun h => hj (by simpa using congrArg π h.symm)
        let a' : Fin n := (π.symm i).pred ha0
        let b' : Fin n := (π.symm j).pred hb0
        have ha' : a'.succ = π.symm i := Fin.succ_pred _ ha0
        have hb' : b'.succ = π.symm j := Fin.succ_pred _ hb0
        obtain ⟨G, π_end, hlen, hpos, hsim⟩ := delete_min_wire rest π hrest
        have hstep : ∀ u : Fin n → ℕ,
            comparator (i, j) (liftVec u ∘ π.symm) = liftVec (comparator (a', b') u) ∘ π.symm := by
          intro u
          funext k
          simp only [comparator, Function.comp_apply]
          by_cases hki : k = i
          · subst hki
            rw [← ha', ← hb', liftVec_succ, liftVec_succ, liftVec_succ]
            simp only [↓reduceIte, comparator]
            omega
          · by_cases hkj : k = j
            · have hab' : b' ≠ a' := by
                intro h
                have : π.symm j = π.symm i := by rw [← hb', ← ha', h]
                exact hij.ne' (π.symm.injective this)
              subst hkj
              rw [← ha', ← hb', liftVec_succ, liftVec_succ, liftVec_succ]
              simp only [hki, ↓reduceIte, comparator, hab']
              omega
            · simp only [hki, hkj, ↓reduceIte]
              cases hx : π.symm k using Fin.cases with
              | zero => rfl
              | succ c' =>
                have hc1 : c' ≠ a' := fun h => hki (π.symm.injective (by rw [hx, h, ha']))
                have hc2 : c' ≠ b' := fun h => hkj (π.symm.injective (by rw [hx, h, hb']))
                simp [liftVec, comparator, hc1, hc2]
        refine ⟨(a', b') :: G, π_end, ?_, ?_, ?_⟩
        · simp only [traceCount, traceStep, hi, hj, or_self, ↓reduceIte, List.length_cons]
          omega
        · simp only [tracePos, traceStep, hi, hj, or_self, ↓reduceIte]
          exact hpos
        · intro u
          simp only [run_cons, hstep u]
          exact hsim (comparator (a', b') u)

private lemma perm_restrict_succ {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (h0 : π 0 = 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k : Fin n, π.symm k.succ = (σ k).succ := by
  have hsym0 : π.symm 0 = 0 := by
    have := congrArg π.symm h0
    simpa using this.symm
  have hne : ∀ k : Fin n, π.symm k.succ ≠ 0 := by
    intro k hk
    have := π.symm.injective (hk.trans hsym0.symm)
    exact Fin.succ_ne_zero k this
  have hne' : ∀ k : Fin n, π k.succ ≠ 0 := by
    intro k hk
    have := π.injective (hk.trans h0.symm)
    exact Fin.succ_ne_zero k this
  let toFun : Fin n → Fin n := fun k => (π.symm k.succ).pred (hne k)
  let invFun : Fin n → Fin n := fun k => (π k.succ).pred (hne' k)
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩
  · intro k
    simp only [invFun, toFun, Fin.succ_pred, Equiv.apply_symm_apply, Fin.pred_succ]
  · intro k
    simp only [invFun, toFun, Fin.succ_pred, Equiv.symm_apply_apply, Fin.pred_succ]
  · intro k
    simp only [toFun, Equiv.coe_fn_mk, Fin.succ_pred]

private lemma wire_deletion_bound {n : ℕ} (L : List (Fin (n + 1) × Fin (n + 1)))
    (hL : IsSortingNetwork L) (w : Fin (n + 1)) :
    tracePos L w = 0 ∧
    ∃ S : List (Fin n × Fin n), IsSortingNetwork S ∧ S.length + traceCount L w ≤ L.length := by
  let π₀ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 w
  have hπ₀0 : π₀ 0 = w := Equiv.swap_apply_left 0 w
  obtain ⟨G, π_end, hlen, hpos, hsim⟩ := delete_min_wire L π₀ hL.1
  rw [hπ₀0] at hlen hpos
  have hπend0 : π_end 0 = 0 := by
    let u₀ : Fin n → ℕ := fun _ => 0
    have hmono : Monotone (run L (liftVec u₀ ∘ π₀.symm)) := hL.2 _
    have hle : run L (liftVec u₀ ∘ π₀.symm) 0 ≤ run L (liftVec u₀ ∘ π₀.symm) (π_end 0) :=
      hmono (Fin.zero_le _)
    rw [hsim u₀] at hle
    simp only [Function.comp_apply, Equiv.symm_apply_apply, liftVec_zero] at hle
    have h0 : liftVec (run G u₀) (π_end.symm 0) = 0 := Nat.eq_zero_of_le_zero hle
    have hsym0 : π_end.symm 0 = 0 := (liftVec_eq_zero_iff _ _).mp h0
    have := congrArg π_end hsym0
    simpa using this.symm
  refine ⟨hpos.symm.trans hπend0, ?_⟩
  obtain ⟨σ, hσ⟩ := perm_restrict_succ π_end hπend0
  have hGsort : ∀ u : Fin n → ℕ, Monotone (run G u ∘ σ) := by
    intro u k₁ k₂ hk
    have hmono : Monotone (run L (liftVec u ∘ π₀.symm)) := hL.2 _
    have hle := hmono (Fin.succ_le_succ_iff.mpr hk)
    rw [hsim u] at hle
    simp only [Function.comp_apply, hσ, liftVec_succ] at hle
    exact Nat.le_of_succ_le_succ hle
  obtain ⟨S, hS, hSlen⟩ := standardize_sorting G σ hGsort
  exact ⟨S, hS, by omega⟩

/-! ### Part 4: The `2^(-d)` Potential Function and Van Voorhis's Bound -/

private noncomputable def potential {N : ℕ} (L : List (Fin N × Fin N)) (k : Fin N) : ℚ :=
  ∑ w : Fin N, if tracePos L w = k then ((2 : ℚ)⁻¹) ^ (traceCount L w) else 0

private lemma potential_le_one {N : ℕ} (L : List (Fin N × Fin N)) (hstd : ∀ c ∈ L, c.1 < c.2) :
    ∀ k : Fin N, potential L k ≤ 1 := by
  induction L using List.reverseRecOn with
  | nil =>
    intro k
    simp only [potential, tracePos, traceCount, pow_zero]
    rw [Finset.sum_ite_eq' Finset.univ k]
    simp
  | append_singleton L c ih =>
    have hLstd : ∀ c' ∈ L, c'.1 < c'.2 := fun c' hc' => hstd c' (List.mem_append_left _ hc')
    have hc : c.1 < c.2 := hstd c (List.mem_append_right _ (List.mem_singleton_self c))
    have ih' := ih hLstd
    intro k
    by_cases hki : k = c.1
    · subst hki
      have hterm : ∀ w : Fin N,
          (if tracePos (L ++ [c]) w = c.1 then ((2 : ℚ)⁻¹) ^ (traceCount (L ++ [c]) w) else 0) =
          (2 : ℚ)⁻¹ * (if tracePos L w = c.1 then ((2 : ℚ)⁻¹) ^ (traceCount L w) else 0) +
          (2 : ℚ)⁻¹ * (if tracePos L w = c.2 then ((2 : ℚ)⁻¹) ^ (traceCount L w) else 0) := by
        intro w
        rw [tracePos_append, traceCount_append]
        simp only [tracePos, traceCount, traceStep, add_zero]
        by_cases h1 : tracePos L w = c.1
        · simp [h1, hc.ne, pow_succ, mul_comm]
        · by_cases h2 : tracePos L w = c.2
          · simp [h2, hc.ne', pow_succ, mul_comm]
          · simp [h1, h2]
      calc potential (L ++ [c]) c.1
          = ∑ w : Fin N, ((2 : ℚ)⁻¹ * (if tracePos L w = c.1 then ((2 : ℚ)⁻¹) ^ (traceCount L w) else 0) +
              (2 : ℚ)⁻¹ * (if tracePos L w = c.2 then ((2 : ℚ)⁻¹) ^ (traceCount L w) else 0)) := by
            unfold potential
            exact Finset.sum_congr rfl fun w _ => hterm w
        _ = (2 : ℚ)⁻¹ * potential L c.1 + (2 : ℚ)⁻¹ * potential L c.2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            rfl
        _ ≤ (2 : ℚ)⁻¹ * 1 + (2 : ℚ)⁻¹ * 1 := by
            have h1 := ih' c.1
            have h2 := ih' c.2
            linarith
        _ = 1 := by norm_num
    · by_cases hkj : k = c.2
      · subst hkj
        have hzero : potential (L ++ [c]) c.2 = 0 := by
          unfold potential
          apply Finset.sum_eq_zero
          intro w _
          rw [tracePos_append]
          simp only [tracePos, traceStep]
          by_cases h : tracePos L w = c.1 ∨ tracePos L w = c.2
          · simp [h, hc.ne]
          · push Not at h
            simp [h.1, h.2]
        rw [hzero]
        norm_num
      · have hsame : potential (L ++ [c]) k = potential L k := by
          unfold potential
          apply Finset.sum_congr rfl
          intro w _
          rw [tracePos_append, traceCount_append]
          simp only [tracePos, traceCount, traceStep, add_zero]
          by_cases h : tracePos L w = c.1 ∨ tracePos L w = c.2
          · rcases h with h1 | h2
            · simp [h1, Ne.symm hki]
            · simp [h2, Ne.symm hki, Ne.symm hkj]
          · push Not at h
            simp [h.1, h.2]
        rw [hsame]
        exact ih' k

private lemma exists_wire_ge_four (L : List (Fin 16 × Fin 16)) (hL : IsSortingNetwork L) :
    ∃ w : Fin 16, 4 ≤ traceCount L w := by
  by_contra hnot
  push Not at hnot
  have hpot : potential L 0 ≤ 1 := potential_le_one L hL.1 0
  have hall0 : ∀ w : Fin 16, tracePos L w = 0 := fun w => (wire_deletion_bound L hL w).1
  have hsum_eq : potential L 0 = ∑ w : Fin 16, ((2 : ℚ)⁻¹) ^ (traceCount L w) := by
    unfold potential
    exact Finset.sum_congr rfl fun w _ => by simp [hall0 w]
  have hterm_ge : ∀ w : Fin 16, ((2 : ℚ)⁻¹) ^ 3 ≤ ((2 : ℚ)⁻¹) ^ (traceCount L w) := by
    intro w
    have hw : traceCount L w ≤ 3 := Nat.lt_succ_iff.mp (hnot w)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
  have hsum_ge : ∑ _w : Fin 16, ((2 : ℚ)⁻¹) ^ 3 ≤ ∑ w : Fin 16, ((2 : ℚ)⁻¹) ^ (traceCount L w) :=
    Finset.sum_le_sum fun w _ => hterm_ge w
  have h16 : (∑ _w : Fin 16, ((2 : ℚ)⁻¹) ^ 3) = (2 : ℚ) := by
    simp [Finset.sum_const]
    norm_num
  linarith

end VanVoorhis15

theorem OMA.solution : OMA.R_oeis_a003075_R1_H2_R1_H4_R1.H1 := by
  unfold OMA.R_oeis_a003075_R1_H2_R1_H4_R1.H1
  open OMA.S_oeis_a003075 in
  have hne : {s | ∃ L : List (Fin 16 × Fin 16), IsSortingNetwork L ∧ L.length = s}.Nonempty :=
    ⟨(VanVoorhis15.selectionNet 16).length, VanVoorhis15.selectionNet 16,
      VanVoorhis15.selectionNet_isSortingNetwork 16, rfl⟩
  obtain ⟨L, hL, hLlen⟩ := Nat.sInf_mem hne
  change L.length = minSize 16 at hLlen
  obtain ⟨w, hw⟩ := VanVoorhis15.exists_wire_ge_four L hL
  obtain ⟨_, S, hS, hSlen⟩ := VanVoorhis15.wire_deletion_bound L hL w
  have hmin15 : minSize 15 ≤ S.length := Nat.sInf_le ⟨S, hS, rfl⟩
  change minSize 15 + 4 ≤ minSize 16
  omega
