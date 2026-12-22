import OMAStatements.S_oeis_a365383

open OMA.S_oeis_a365383

theorem OMA.solution : type_of% @OMA.S_oeis_a365383.main := by
  classical
  have Rm {n k} {p : Nat.Partition n} (h : Represents p k) (j : ℕ) : Represents p (k + n * j) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      obtain ⟨xs, h1, h2⟩ := ih
      exact ⟨xs + p.parts, fun x hx => (Multiset.mem_add.1 hx).elim (h1 x) id, by simp [h2, p.parts_sum, Nat.mul_succ, add_assoc]⟩
  constructor
  · intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨0,fun k _ => rfl⟩
    -- One representative per nonempty residue class of each partition.
    have ev (x : Nat.Partition n × Fin n) : ∃ M, ∀ k ≥ M, k%n = x.2.val →
        Represents x.1 (k+n) → Represents x.1 k := by
      by_cases h : ∃ b, b%n = x.2.val ∧ Represents x.1 b
      · obtain ⟨b,hb,hp⟩ := h
        refine ⟨b,fun k hk e _ => ?_⟩
        obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hk).mp (hb.trans e.symm)
        simpa [← hj, Nat.add_sub_of_le hk] using Rm hp j
      · exact ⟨0,fun k _ e g => (h ⟨k+n,by simpa using e,g⟩).elim⟩
    choose M hM using ev
    refine ⟨Finset.univ.sup M,fun k hk => ?_⟩
    unfold row
    congr 1
    ext p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hM (p,⟨k%n,Nat.mod_lt _ hn⟩) k ((Finset.le_sup (Finset.mem_univ _)).trans hk)
      rfl,fun h => by simpa using Rm h 1⟩
  · rintro n t hn ⟨K,hK⟩
    have full : row n (n*K+t) = (Finset.univ : Finset (Nat.Partition n)).card := by
      rw [hK (n*K) (Nat.le_mul_of_pos_left K hn), row, Finset.card_filter_eq_iff]
      exact fun p _ => by simpa using Rm (k:=0) (p:=p) ⟨0,by simp,by simp⟩ K
    rw [row, Finset.card_filter_eq_iff] at full
    obtain ⟨xs,h,e⟩ := full (.indiscrete n) (Finset.mem_univ _)
    refine (Nat.dvd_add_right (dvd_mul_right n K)).mp (e ▸ Multiset.dvd_sum fun x hx => ?_)
    have eq := h x hx
    rw [Nat.Partition.indiscrete_parts hn.ne', Multiset.mem_singleton] at eq
    rw [eq]
