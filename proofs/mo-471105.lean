import OMAStatements.S_mo_471105
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

open Filter Set
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471105.main) := by
  rintro ⟨p, hp, g, hg⟩
  let _ : Fact p.Prime := hp
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hd (x : ℚ_[p]) : Dense ({x}ᶜ : Set ℚ_[p]) := by
    rw [dense_compl_singleton_iff_not_open]
    intro hx
    have ht : Tendsto (fun n : ℕ => x + (p : ℚ_[p]) ^ n) atTop (𝓝 x) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := x)).add
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p)))
    have he := ht.eventually (hx.mem_nhds (mem_singleton x))
    obtain ⟨n, hn⟩ := he.exists
    have hn' : x + (p : ℚ_[p]) ^ n ∈ ({x} : Set ℚ_[p]) := hn
    have heq : x + (p : ℚ_[p]) ^ n = x + 0 := by
      simpa only [mem_singleton_iff, add_zero] using hn'
    exact pow_ne_zero n hp0 (add_left_cancel heq)
  have hdense : Dense (⋂ n, ({g n}ᶜ : Set ℚ_[p])) :=
    dense_iInter_of_isOpen_nat (fun _ => isOpen_compl_singleton) (fun n => hd (g n))
  obtain ⟨x, hx⟩ := hdense.nonempty
  obtain ⟨n, rfl⟩ := hg x
  exact (mem_iInter.mp hx n) (mem_singleton _)
