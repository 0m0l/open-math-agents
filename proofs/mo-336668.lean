import OMAStatements.S_mo_336668

open Filter

theorem OMA.mo336668_log (x e : ℕ) (h : x < 2 ^ e) : Nat.log 2 (x + 2 ^ e) = e := by
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
  constructor
  · omega
  · rw [pow_succ]
    omega

theorem OMA.mo336668_neBot (par : ℕ → Prop) (hpar : ∀ a : ℕ, ∃ e, a < e ∧ par e) :
    NeBot (atTop ⊓ 𝓟 {m : ℕ+ | ∃ e, par e ∧ (m : ℕ) = 2 ^ e}) := by
  rw [inf_principal_neBot_iff]
  intro U hU
  rw [mem_atTop_sets] at hU
  obtain ⟨a, ha⟩ := hU
  obtain ⟨e, hae, he⟩ := hpar (a : ℕ)
  refine ⟨⟨2 ^ e, by positivity⟩, ha _ ?_, e, he, rfl⟩
  have : e < 2 ^ e := Nat.lt_two_pow_self
  show (a : ℕ) ≤ 2 ^ e
  omega

theorem OMA.solution : type_of% @OMA.S_mo_336668.main := by
  let E : Set ℕ+ := {m | ∃ e, Even e ∧ (m : ℕ) = 2 ^ e}
  let O : Set ℕ+ := {m | ∃ e, Odd e ∧ (m : ℕ) = 2 ^ e}
  let A : Set ℕ+ := {s | Odd (Nat.log 2 (s : ℕ))}
  have hE : NeBot (atTop ⊓ 𝓟 E) :=
    OMA.mo336668_neBot (fun e => Even e) (fun a => ⟨2 * a + 2, by omega, ⟨a + 1, by ring⟩⟩)
  have hO : NeBot (atTop ⊓ 𝓟 O) :=
    OMA.mo336668_neBot (fun e => Odd e) (fun a => ⟨2 * a + 1, by omega, ⟨a, by ring⟩⟩)
  let p := Ultrafilter.of (atTop ⊓ 𝓟 E)
  let q := Ultrafilter.of (atTop ⊓ 𝓟 O)
  have hp : ∀ x : ℕ+, Set.Ioi x ∩ E ∈ p := fun x =>
    Ultrafilter.of_le _ (inter_mem_inf (Ioi_mem_atTop x) (mem_principal_self E))
  have hq : ∀ x : ℕ+, Set.Ioi x ∩ O ∈ q := fun x =>
    Ultrafilter.of_le _ (inter_mem_inf (Ioi_mem_atTop x) (mem_principal_self O))
  refine ⟨p, q, ?_⟩
  intro heq
  have h1 : A ∈ p.bind (fun n => q.map (fun m => n + m)) := by
    have : A ∈ (Filter.bind (p : Filter ℕ+)
        fun n => ((q.map (fun m => n + m) : Ultrafilter ℕ+) : Filter ℕ+)) := by
      apply Filter.mem_bind'.2
      apply Filter.univ_mem'
      intro n
      show A ∈ q.map (fun m => n + m)
      rw [Ultrafilter.mem_map]
      apply Filter.mem_of_superset (hq n)
      rintro m ⟨hm1, e, he, hme⟩
      have hlt : (n : ℕ) < (m : ℕ) := hm1
      show Odd (Nat.log 2 ((n + m : ℕ+) : ℕ))
      rw [PNat.add_coe, hme]
      rw [hme] at hlt
      rw [OMA.mo336668_log _ _ hlt]
      exact he
    exact this
  have h2 : A ∉ q.bind (fun m => p.map (fun n => n + m)) := by
    intro hA
    have hA' : A ∈ (Filter.bind (q : Filter ℕ+)
        fun m => ((p.map (fun n => n + m) : Ultrafilter ℕ+) : Filter ℕ+)) := hA
    have h3 := Filter.mem_bind'.1 hA'
    obtain ⟨m, hm⟩ := Filter.nonempty_of_mem h3
    have hm' : A ∈ p.map (fun n => n + m) := hm
    rw [Ultrafilter.mem_map] at hm'
    have hc : ((fun n => n + m) ⁻¹' A)ᶜ ∈ p := by
      apply Filter.mem_of_superset (hp m)
      rintro n ⟨hn1, e, he, hne⟩ hn
      have hlt : (m : ℕ) < (n : ℕ) := hn1
      have hn' : Odd (Nat.log 2 ((n + m : ℕ+) : ℕ)) := hn
      rw [PNat.add_coe, hne, add_comm] at hn'
      rw [hne] at hlt
      rw [OMA.mo336668_log _ _ hlt] at hn'
      exact (Nat.not_odd_iff_even.2 he) hn'
    exact (Ultrafilter.compl_mem_iff_notMem.1 hc) hm'
  rw [heq] at h1
  exact h2 h1
