import OMAReductions.R_Erdos86_erdos_86_R3

/-!
# Cubic-Jensen Upper Bound for C4-Free Subgraphs of the Hypercube (`Erdos86.erdos_86.R3.H1`)

We prove that for every sufficiently large `n` (`n ≥ 10000`), every subgraph `H ≤ hypercube n`
with at least `(63 / 100) * n * 2 ^ (n - 1)` edges contains a copy of `cycleGraph 4`.

Suppose `H` is `C4`-free. Fix three pairwise distinct coordinates `i, j, k : Fin n`.
In each 3-dimensional subcube determined by fixing all coordinates outside `{i, j, k}`,
the 8 vertices split into two parity classes of size 4. Two distinct vertices in the same
parity class differ in exactly two of `{i, j, k}`, so if both are incident in `H` to all
three directions `{i, j, k}` they span a `C4` in `H`. Hence at most 2 vertices in each
`Q3` fibre have all three edges in `H`, giving
`4 * ∑ v, d(v) * (d(v) - 1) * (d(v) - 2) ≤ n * (n - 1) * (n - 2) * 2 ^ n`.
Applying the exact cubic tangent inequality
`x(x - 1)(x - 2) ≥ μ(μ - 1)(μ - 2) + (3μ² - 6μ + 2)(x - μ)` at `μ = (63 / 100) * n`
yields `4 * μ * (μ - 1) * (μ - 2) ≤ n * (n - 1) * (n - 2)`, contradicting
`4 * (63 / 100)³ = 1.000188 > 1` for `n ≥ 10000`.
-/

open Filter SimpleGraph Finset
open scoped Classical BigOperators

namespace OMA.Proof_Erdos86_erdos_86_R3_H1

private def flip {n : ℕ} (v : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update v i (!v i)

private lemma flip_apply_self {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    flip v i i = !v i := by
  simp [flip]

private lemma flip_apply_ne {n : ℕ} (v : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    flip v i j = v j := by
  simp [flip, h]

private lemma flip_flip {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    flip (flip v i) i = v := by
  funext r
  by_cases h : r = i
  · subst h; simp [flip]
  · simp [flip, h]

private lemma flip_comm {n : ℕ} (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    flip (flip v i) j = flip (flip v j) i := by
  funext r
  by_cases hri : r = i
  · subst hri; simp [flip, hij]
  · by_cases hrj : r = j
    · subst hrj; simp [flip, hri]
    · simp [flip, hri, hrj]

private lemma flip_ne_self {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    flip v i ≠ v := by
  intro h
  have := congrFun h i
  rw [flip_apply_self] at this
  cases hvi : v i <;> simp [hvi] at this

private lemma flip_inj_coord {n : ℕ} (v : Fin n → Bool) {i j : Fin n}
    (h : flip v i = flip v j) : i = j := by
  by_contra hij
  have := congrFun h i
  rw [flip_apply_self, flip_apply_ne v hij] at this
  cases hvi : v i <;> simp [hvi] at this

private lemma hypercube_adj_iff {n : ℕ} (u v : Fin n → Bool) :
    (hypercube n).Adj u v ↔ ∃ i : Fin n, v = flip u i := by
  change (Finset.univ.filter fun i : Fin n => u i ≠ v i).card = 1 ↔ _
  constructor
  · intro hcard
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hcard
    refine ⟨i, ?_⟩
    funext r
    by_cases hri : r = i
    · subst hri
      have hmem : r ∈ Finset.univ.filter (fun j : Fin n => u j ≠ v j) := by
        rw [hi]; exact Finset.mem_singleton_self r
      have hne : u r ≠ v r := (Finset.mem_filter.1 hmem).2
      rw [flip_apply_self]
      cases hur : u r <;> cases hvr : v r <;> simp_all
    · have hnmem : r ∉ Finset.univ.filter (fun j : Fin n => u j ≠ v j) := by
        rw [hi]; exact Finset.notMem_singleton.2 hri
      have heq : u r = v r := by
        by_contra hne
        exact hnmem (Finset.mem_filter.2 ⟨Finset.mem_univ r, hne⟩)
      rw [flip_apply_ne u hri, heq]
  · rintro ⟨i, rfl⟩
    have hset : (Finset.univ.filter fun r : Fin n => u r ≠ flip u i r) = {i} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hne
        by_contra hri
        exact hne (flip_apply_ne u hri).symm
      · rintro rfl
        rw [flip_apply_self]
        cases hur : u r <;> simp
    rw [hset, Finset.card_singleton]

private lemma c4_of_two_coords {n : ℕ} {H : SimpleGraph (Fin n → Bool)}
    (u : Fin n → Bool) {i j : Fin n} (hij : i ≠ j)
    (h1 : H.Adj u (flip u i))
    (h2 : H.Adj (flip u i) (flip (flip u i) j))
    (h3 : H.Adj (flip (flip u i) j) (flip u j))
    (h4 : H.Adj (flip u j) u) :
    cycleGraph 4 ⊑ H := by
  let f : Fin 4 → (Fin n → Bool) := fun a =>
    match a with
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => flip u i
    | ⟨2, _⟩ => flip (flip u i) j
    | ⟨3, _⟩ => flip u j
  have h02 : u ≠ flip (flip u i) j := by
    intro h
    have hi := congrFun h i
    rw [flip_apply_ne _ hij, flip_apply_self] at hi
    cases hui : u i <;> simp [hui] at hi
  have h23 : flip (flip u i) j ≠ flip u j := by
    intro h
    have hi := congrFun h i
    rw [flip_apply_ne _ hij, flip_apply_ne _ hij, flip_apply_self] at hi
    cases hui : u i <;> simp [hui] at hi
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals exfalso
    · exact flip_ne_self u i hab.symm
    · exact h02 hab
    · exact flip_ne_self u j hab.symm
    · exact flip_ne_self u i hab
    · exact flip_ne_self (flip u i) j hab.symm
    · exact hij (flip_inj_coord u hab)
    · exact h02 hab.symm
    · exact flip_ne_self (flip u i) j hab
    · exact h23 hab
    · exact flip_ne_self u j hab
    · exact hij (flip_inj_coord u hab.symm)
    · exact h23 hab.symm
  let hhom : (cycleGraph 4) →g H := {
    toFun := f
    map_rel' := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> (simp [cycleGraph] at hab <;> try contradiction)
      · exact h1
      · exact h4.symm
      · exact h1.symm
      · exact h2
      · exact h2.symm
      · exact h3
      · exact h4
      · exact h3.symm
  }
  exact ⟨⟨hhom, hf_inj⟩⟩

private lemma bool_xor3_all_ne {a1 a2 b1 b2 c1 c2 : Bool}
    (h : xor a1 (xor b1 c1) = xor a2 (xor b2 c2))
    (ha : a1 ≠ a2) (hb : b1 ≠ b2) (hc : c1 ≠ c2) : False := by
  revert a1 a2 b1 b2 c1 c2 h ha hb hc; decide

private lemma bool_xor3_one_ne {a1 a2 b1 b2 c1 c2 : Bool}
    (h : xor a1 (xor b1 c1) = xor a2 (xor b2 c2))
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 ≠ c2) : False := by
  revert a1 a2 b1 b2 c1 c2 h ha hb hc; decide

private def good3 {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (i j k : Fin n)
    (v : Fin n → Bool) : Prop :=
  H.Adj v (flip v i) ∧ H.Adj v (flip v j) ∧ H.Adj v (flip v k)

private def par3 {n : ℕ} (i j k : Fin n) (v : Fin n → Bool) : Bool :=
  xor (v i) (xor (v j) (v k))

private lemma q3_parity_unique {n : ℕ} {H : SimpleGraph (Fin n → Bool)}
    (hfree : ¬ (cycleGraph 4 ⊑ H))
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {u w : Fin n → Bool}
    (hout : ∀ r : Fin n, r ≠ i → r ≠ j → r ≠ k → u r = w r)
    (hpar : par3 i j k u = par3 i j k w)
    (hu : good3 H i j k u) (hw : good3 H i j k w) : u = w := by
  by_contra hne
  have h1 : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
      (∀ r : Fin n, r ≠ a → r ≠ b → r ≠ c → u r = w r) →
      u a ≠ w a → u b ≠ w b → u c = w c →
      H.Adj u (flip u a) → H.Adj u (flip u b) →
      H.Adj w (flip w a) → H.Adj w (flip w b) → False := by
    intro a b c hab hac hbc hout' ha hb hc hua hub hwa hwb
    have hweq : w = flip (flip u a) b := by
      funext r
      by_cases hra : r = a
      · subst hra
        rw [flip_apply_ne _ hab, flip_apply_self]
        cases hua' : u r <;> cases hwa' : w r <;> simp_all
      · by_cases hrb : r = b
        · subst hrb
          rw [flip_apply_self, flip_apply_ne _ (Ne.symm hab)]
          cases hub' : u r <;> cases hwb' : w r <;> simp_all
        · rw [flip_apply_ne _ hrb, flip_apply_ne _ hra]
          by_cases hrc : r = c
          · subst hrc; exact hc.symm
          · exact (hout' r hra hrb hrc).symm
    have hfa : flip w b = flip u a := by rw [hweq, flip_flip]
    have hfb : flip w a = flip u b := by rw [hweq, flip_comm u hab, flip_flip]
    apply hfree
    exact c4_of_two_coords u hab hua
      (by rw [← hweq, ← hfa]; exact hwb.symm)
      (by rw [← hweq, ← hfb]; exact hwa)
      hub.symm
  by_cases hi : u i = w i
  · by_cases hj : u j = w j
    · by_cases hk : u k = w k
      · apply hne; funext r
        by_cases hri : r = i
        · subst hri; exact hi
        · by_cases hrj : r = j
          · subst hrj; exact hj
          · by_cases hrk : r = k
            · subst hrk; exact hk
            · exact hout r hri hrj hrk
      · exact bool_xor3_one_ne hpar hi hj hk
    · by_cases hk : u k = w k
      · exact bool_xor3_one_ne (by simpa only [par3, Bool.xor_comm, Bool.xor_left_comm] using hpar) hi hk hj
      · exact h1 j k i hjk hij.symm hik.symm (fun r h1 h2 h3 => hout r h3 h1 h2)
          hj hk hi hu.2.1 hu.2.2 hw.2.1 hw.2.2
  · by_cases hj : u j = w j
    · by_cases hk : u k = w k
      · exact bool_xor3_one_ne (by simpa only [par3, Bool.xor_comm, Bool.xor_left_comm] using hpar) hj hk hi
      · exact h1 i k j hik hij hjk.symm (fun r h1 h2 h3 => hout r h1 h3 h2)
          hi hk hj hu.1 hu.2.2 hw.1 hw.2.2
    · by_cases hk : u k = w k
      · exact h1 i j k hij hik hjk hout hi hj hk hu.1 hu.2.1 hw.1 hw.2.1
      · exact bool_xor3_all_ne hpar hi hj hk

private lemma card_good3_mul_four_le {n : ℕ} (hn : 3 ≤ n) {H : SimpleGraph (Fin n → Bool)}
    (hfree : ¬ (cycleGraph 4 ⊑ H))
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    4 * (Finset.univ.filter (good3 H i j k)).card ≤ 2 ^ n := by
  let R := {r : Fin n // r ≠ i ∧ r ≠ j ∧ r ≠ k}
  let φ : (Fin n → Bool) → (R → Bool) × Bool := fun v => (fun r => v r.1, par3 i j k v)
  have hinj : Set.InjOn φ ↑(Finset.univ.filter (good3 H i j k)) := by
    intro u hu w hw hφ
    have hu' : good3 H i j k u := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
    have hw' : good3 H i j k w := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
    have hout : ∀ r : Fin n, r ≠ i → r ≠ j → r ≠ k → u r = w r := fun r h1 h2 h3 =>
      congrFun (congrArg Prod.fst hφ) ⟨r, h1, h2, h3⟩
    have hpar : par3 i j k u = par3 i j k w := congrArg Prod.snd hφ
    exact q3_parity_unique hfree hij hik hjk hout hpar hu' hw'
  have hcard_le : (Finset.univ.filter (good3 H i j k)).card ≤ Fintype.card ((R → Bool) × Bool) := by
    calc (Finset.univ.filter (good3 H i j k)).card
        = ((Finset.univ.filter (good3 H i j k)).image φ).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset ((R → Bool) × Bool)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card ((R → Bool) × Bool) := Finset.card_univ
  have hR_card : Fintype.card R = n - 3 := by
    have hset : (Finset.univ.filter fun r : Fin n => r ≠ i ∧ r ≠ j ∧ r ≠ k) =
        ((Finset.univ.erase i).erase j).erase k := by
      ext r
      simp [and_comm, and_assoc]
    rw [Fintype.card_subtype, hset]
    have h1 : k ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩⟩
    have h2 : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h2,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have htarget : Fintype.card ((R → Bool) × Bool) = 2 ^ (n - 3) * 2 := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, hR_card]
  rw [htarget] at hcard_le
  have hpow : 4 * (2 ^ (n - 3) * 2) = 2 ^ n := by
    calc 4 * (2 ^ (n - 3) * 2) = 2 ^ (n - 3) * 2 ^ 3 := by ring
      _ = 2 ^ (n - 3 + 3) := (pow_add 2 (n - 3) 3).symm
      _ = 2 ^ n := by rw [Nat.sub_add_cancel hn]
  calc 4 * (Finset.univ.filter (good3 H i j k)).card
      ≤ 4 * (2 ^ (n - 3) * 2) := Nat.mul_le_mul_left 4 hcard_le
    _ = 2 ^ n := hpow

private lemma card_distinct_triples (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
      fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2).card = n * (n - 1) * (n - 2) := by
  let S : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
  let T := Finset.univ.sigma fun i : Fin n =>
    (Finset.univ.erase i).sigma fun j : Fin n => (Finset.univ.erase i).erase j
  have hcard_eq : S.card = T.card := by
    refine Finset.card_bij (fun p _ => ⟨p.1, ⟨p.2.1, p.2.2⟩⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 hp).2
      exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_sigma.2
        ⟨Finset.mem_erase.2 ⟨h1.symm, Finset.mem_univ _⟩,
         Finset.mem_erase.2 ⟨h3.symm, Finset.mem_erase.2 ⟨h2.symm, Finset.mem_univ _⟩⟩⟩⟩
    · intro p1 _ p2 _ h
      cases p1; cases p2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      obtain ⟨rfl, h2⟩ := h
      exact Prod.ext rfl (Prod.ext h2.1 h2.2)
    · intro x hx
      obtain ⟨_, hx2⟩ := Finset.mem_sigma.1 hx
      obtain ⟨hj, hk⟩ := Finset.mem_sigma.1 hx2
      have h1 : x.1 ≠ x.2.1 := (Finset.mem_erase.1 hj).1.symm
      have h3 : x.2.1 ≠ x.2.2 := (Finset.mem_erase.1 hk).1.symm
      have h2 : x.1 ≠ x.2.2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1.symm
      exact ⟨(x.1, x.2.1, x.2.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩, rfl⟩
  rw [hcard_eq]
  simp only [T, Finset.card_sigma]
  calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ((Finset.univ.erase i).erase j).card
      = ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, (n - 2) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
        omega
    _ = ∑ _i : Fin n, (n - 1) * (n - 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = n * (n - 1) * (n - 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

private lemma card_good_triples_at_vertex {n : ℕ} {H : SimpleGraph (Fin n → Bool)}
    (hH : H ≤ hypercube n) (v : Fin n → Bool) :
    ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
      fun p => (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) ∧ good3 H p.1 p.2.1 p.2.2 v).card =
      H.degree v * (H.degree v - 1) * (H.degree v - 2) := by
  let N : Finset (Fin n) := Finset.univ.filter fun i : Fin n => H.Adj v (flip v i)
  have hN_card : N.card = H.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => flip v i) ?_ ?_ ?_
    · intro i hi
      exact (SimpleGraph.mem_neighborFinset H v (flip v i)).2 (Finset.mem_filter.1 hi).2
    · intro i _ j _ h; exact flip_inj_coord v h
    · intro w hw
      have hadj : H.Adj v w := (SimpleGraph.mem_neighborFinset H v w).1 hw
      obtain ⟨i, rfl⟩ := (hypercube_adj_iff v w).1 (hH hadj)
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hadj⟩, rfl⟩
  let S := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    fun p => (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) ∧ good3 H p.1 p.2.1 p.2.2 v
  let T := N.sigma fun i => (N.erase i).sigma fun j => (N.erase i).erase j
  have hST : S.card = T.card := by
    refine Finset.card_bij (fun p _ => ⟨p.1, ⟨p.2.1, p.2.2⟩⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨⟨h1, h2, h3⟩, ha, hb, hc⟩ := (Finset.mem_filter.1 hp).2
      have hiN : p.1 ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
      have hjN : p.2.1 ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩
      have hkN : p.2.2 ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
      exact Finset.mem_sigma.2 ⟨hiN, Finset.mem_sigma.2
        ⟨Finset.mem_erase.2 ⟨h1.symm, hjN⟩,
         Finset.mem_erase.2 ⟨h3.symm, Finset.mem_erase.2 ⟨h2.symm, hkN⟩⟩⟩⟩
    · intro p1 _ p2 _ h
      cases p1; cases p2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      obtain ⟨rfl, h2⟩ := h
      exact Prod.ext rfl (Prod.ext h2.1 h2.2)
    · intro x hx
      obtain ⟨hiN, hx2⟩ := Finset.mem_sigma.1 hx
      obtain ⟨hj, hk⟩ := Finset.mem_sigma.1 hx2
      have h1 : x.1 ≠ x.2.1 := (Finset.mem_erase.1 hj).1.symm
      have hjN : x.2.1 ∈ N := (Finset.mem_erase.1 hj).2
      have h3 : x.2.1 ≠ x.2.2 := (Finset.mem_erase.1 hk).1.symm
      have h2 : x.1 ≠ x.2.2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1.symm
      have hkN : x.2.2 ∈ N := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).2
      exact ⟨(x.1, x.2.1, x.2.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨h1, h2, h3⟩,
        (Finset.mem_filter.1 hiN).2, (Finset.mem_filter.1 hjN).2, (Finset.mem_filter.1 hkN).2⟩, rfl⟩
  rw [hST, ← hN_card]
  simp only [T, Finset.card_sigma]
  calc ∑ i ∈ N, ∑ j ∈ N.erase i, ((N.erase i).erase j).card
      = ∑ i ∈ N, ∑ _j ∈ N.erase i, (N.card - 2) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi]
        omega
    _ = ∑ _i ∈ N, (N.card - 1) * (N.card - 2) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem hi, smul_eq_mul]
    _ = N.card * (N.card - 1) * (N.card - 2) := by
        rw [Finset.sum_const, smul_eq_mul, mul_assoc]

private lemma double_count_bound {n : ℕ} (hn : 3 ≤ n) {H : SimpleGraph (Fin n → Bool)}
    (hH : H ≤ hypercube n) (hfree : ¬ (cycleGraph 4 ⊑ H)) :
    4 * (∑ v : Fin n → Bool, H.degree v * (H.degree v - 1) * (H.degree v - 2)) ≤
      n * (n - 1) * (n - 2) * 2 ^ n := by
  let D : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
  have hswap :
      ∑ v : Fin n → Bool, H.degree v * (H.degree v - 1) * (H.degree v - 2) =
        ∑ p ∈ D, (Finset.univ.filter (good3 H p.1 p.2.1 p.2.2)).card := by
    calc ∑ v : Fin n → Bool, H.degree v * (H.degree v - 1) * (H.degree v - 2)
        = ∑ v : Fin n → Bool,
            ((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
              fun p => (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) ∧
                good3 H p.1 p.2.1 p.2.2 v).card := by
          refine Finset.sum_congr rfl fun v _ => (card_good_triples_at_vertex hH v).symm
      _ = ∑ v : Fin n → Bool, ∑ p ∈ D, if good3 H p.1 p.2.1 p.2.2 v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h1 : p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 <;>
            by_cases h2 : good3 H p.1 p.2.1 p.2.2 v <;> simp [h1, h2]
      _ = ∑ p ∈ D, ∑ v : Fin n → Bool, if good3 H p.1 p.2.1 p.2.2 v then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ p ∈ D, (Finset.univ.filter (good3 H p.1 p.2.1 p.2.2)).card := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hswap, Finset.mul_sum]
  calc ∑ p ∈ D, 4 * (Finset.univ.filter (good3 H p.1 p.2.1 p.2.2)).card
      ≤ ∑ _p ∈ D, 2 ^ n := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 hp).2
        exact card_good3_mul_four_le hn hfree h1 h2 h3
    _ = D.card * 2 ^ n := by rw [Finset.sum_const, smul_eq_mul]
    _ = n * (n - 1) * (n - 2) * 2 ^ n := by rw [card_distinct_triples n]

private lemma nat_falling3_cast (d : ℕ) :
    ((d * (d - 1) * (d - 2) : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
  rcases d with _ | _ | _ | k
  · simp
  · simp
  · simp
  · have h1 : 1 ≤ k + 3 := by omega
    have h2 : 2 ≤ k + 3 := by omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one, Nat.cast_ofNat]

private lemma cubic_tangent_le {x μ : ℝ} (hx : 0 ≤ x) (hμ : 2 ≤ μ) :
    μ * (μ - 1) * (μ - 2) + (3 * μ ^ 2 - 6 * μ + 2) * (x - μ) ≤
      x * (x - 1) * (x - 2) := by
  have hid :
      x * (x - 1) * (x - 2) - (μ * (μ - 1) * (μ - 2) + (3 * μ ^ 2 - 6 * μ + 2) * (x - μ)) =
        (x - μ) ^ 2 * (x + 2 * μ - 3) := by ring
  have hnn : 0 ≤ (x - μ) ^ 2 * (x + 2 * μ - 3) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

private theorem main_proof : OMA.R_Erdos86_erdos_86_R3.H1 := by
  unfold OMA.R_Erdos86_erdos_86_R3.H1
  rw [Filter.eventually_atTop]
  refine ⟨10000, fun n hn H hH hE => ?_⟩
  by_contra hfree
  have hn3 : 3 ≤ n := by omega
  have h1le : 1 ≤ n := by omega
  have h2le : 2 ≤ n := by omega
  have hdc_nat := double_count_bound hn3 hH hfree
  have hdc : 4 * (∑ v : Fin n → Bool,
      (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) * ((H.degree v : ℝ) - 2)) ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (2 : ℝ) ^ n := by
    have hcast : ((4 * ∑ v : Fin n → Bool, H.degree v * (H.degree v - 1) * (H.degree v - 2) : ℕ) : ℝ) ≤
        ((n * (n - 1) * (n - 2) * 2 ^ n : ℕ) : ℝ) := by exact_mod_cast hdc_nat
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hcast
    have hsum_eq : (∑ v : Fin n → Bool, ((H.degree v * (H.degree v - 1) * (H.degree v - 2) : ℕ) : ℝ)) =
        ∑ v : Fin n → Bool, (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) * ((H.degree v : ℝ) - 2) :=
      Finset.sum_congr rfl fun v _ => nat_falling3_cast (H.degree v)
    rw [hsum_eq] at hcast
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub h1le, Nat.cast_sub h2le, Nat.cast_one, Nat.cast_ofNat] at hcast
    exact hcast
  -- Handshaking: ∑ v, H.degree v ≥ μ * 2^n where μ = (63/100) * n
  let μ : ℝ := (63 / 100 : ℝ) * (n : ℝ)
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hμ2 : 2 ≤ μ := by dsimp only [μ]; linarith
  have hdeg_sum_nat : ∑ v : Fin n → Bool, H.degree v = 2 * H.edgeSet.ncard := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hdeg_sum : μ * (2 : ℝ) ^ n ≤ ∑ v : Fin n → Bool, (H.degree v : ℝ) := by
    have hcast : ∑ v : Fin n → Bool, (H.degree v : ℝ) = 2 * (H.edgeSet.ncard : ℝ) := by
      exact_mod_cast hdeg_sum_nat
    rw [hcast]
    have hpow : (2 : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) = (2 : ℝ) ^ n := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel h1le]
    have hmul : 2 * ((63 / 100 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ)) ≤ 2 * (H.edgeSet.ncard : ℝ) :=
      mul_le_mul_of_nonneg_left hE (by norm_num)
    have hlhs : 2 * ((63 / 100 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ)) = μ * (2 : ℝ) ^ n := by
      dsimp only [μ]
      calc 2 * ((63 / 100 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ))
          = (63 / 100 : ℝ) * (n : ℝ) * (2 * (2 : ℝ) ^ (n - 1 : ℕ)) := by ring
        _ = (63 / 100 : ℝ) * (n : ℝ) * (2 : ℝ) ^ n := by rw [hpow]
    linarith
  -- Apply cubic tangent inequality to every vertex
  have htan_sum :
      (2 : ℝ) ^ n * (μ * (μ - 1) * (μ - 2)) ≤
        ∑ v : Fin n → Bool, (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) * ((H.degree v : ℝ) - 2) := by
    have h1 : ∑ v : Fin n → Bool,
        (μ * (μ - 1) * (μ - 2) + (3 * μ ^ 2 - 6 * μ + 2) * ((H.degree v : ℝ) - μ)) ≤
        ∑ v : Fin n → Bool, (H.degree v : ℝ) * ((H.degree v : ℝ) - 1) * ((H.degree v : ℝ) - 2) :=
      Finset.sum_le_sum fun v _ => cubic_tangent_le (Nat.cast_nonneg _) hμ2
    have hcard_V : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; rfl
    have h2 : ∑ v : Fin n → Bool,
        (μ * (μ - 1) * (μ - 2) + (3 * μ ^ 2 - 6 * μ + 2) * ((H.degree v : ℝ) - μ)) =
        (2 : ℝ) ^ n * (μ * (μ - 1) * (μ - 2)) +
          (3 * μ ^ 2 - 6 * μ + 2) * ((∑ v : Fin n → Bool, (H.degree v : ℝ)) - μ * (2 : ℝ) ^ n) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_V,
          ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_V]
      ring
    have hslope : 0 ≤ 3 * μ ^ 2 - 6 * μ + 2 := by nlinarith
    have hdiff : 0 ≤ (∑ v : Fin n → Bool, (H.degree v : ℝ)) - μ * (2 : ℝ) ^ n := by linarith
    have hprod : 0 ≤ (3 * μ ^ 2 - 6 * μ + 2) *
        ((∑ v : Fin n → Bool, (H.degree v : ℝ)) - μ * (2 : ℝ) ^ n) :=
      mul_nonneg hslope hdiff
    linarith
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h4le : 4 * (μ * (μ - 1) * (μ - 2)) ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hmul : (2 : ℝ) ^ n * (4 * (μ * (μ - 1) * (μ - 2))) ≤
        (2 : ℝ) ^ n * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by linarith
    exact le_of_mul_le_mul_left hmul h2pow_pos
  have hstrict : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) < 4 * (μ * (μ - 1) * (μ - 2)) := by
    dsimp only [μ]
    have hgap :
        4 * ((63 / 100 : ℝ) * (n : ℝ) * ((63 / 100 : ℝ) * (n : ℝ) - 1) *
            ((63 / 100 : ℝ) * (n : ℝ) - 2)) -
          (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) =
        (n : ℝ) * ((188 / 1000000 : ℝ) * (n : ℝ) ^ 2 - (17628 / 10000 : ℝ) * (n : ℝ) +
          (304 / 100 : ℝ)) := by ring
    have hquad : (0 : ℝ) <
        (188 / 1000000 : ℝ) * (n : ℝ) ^ 2 - (17628 / 10000 : ℝ) * (n : ℝ) + (304 / 100 : ℝ) := by
      nlinarith
    have hpos : (0 : ℝ) < (n : ℝ) *
        ((188 / 1000000 : ℝ) * (n : ℝ) ^ 2 - (17628 / 10000 : ℝ) * (n : ℝ) + (304 / 100 : ℝ)) :=
      mul_pos (by linarith) hquad
    linarith
  linarith

end OMA.Proof_Erdos86_erdos_86_R3_H1

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R3.H1 :=
  OMA.Proof_Erdos86_erdos_86_R3_H1.main_proof
