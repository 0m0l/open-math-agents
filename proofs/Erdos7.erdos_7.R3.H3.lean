import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib

namespace E7R3H3

theorem core_gt (p m : ℕ) (hp : 0 < p) (hm : 1 < m) (hpm : p ∣ m) (hne : m ≠ p) :
    1 < m / p := by
  obtain ⟨k, rfl⟩ := hpm
  rw [Nat.mul_div_cancel_left k hp]
  rcases k with _ | _ | k
  · simp at hm
  · simp at hne
  · omega

theorem core_not_dvd (p m : ℕ) (hp : p.Prime) (hsq : Squarefree m) (hpm : p ∣ m) :
    ¬ p ∣ m / p := by
  intro h
  exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p (Nat.mul_dvd_of_dvd_div hpm h)))

theorem dvd_diff {d w z a : ℤ} (h1 : d ∣ w - a) (h2 : d ∣ w - z) : d ∣ z - a := by
  have h := dvd_sub h1 h2
  rwa [show w - a - (w - z) = z - a by ring] at h

end E7R3H3

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H3 := by
  unfold OMA.R_Erdos7_erdos_7_R3.H3
  dsimp only
  intro p F hF
  classical
  obtain ⟨⟨hp, hp3, hcov, hmod, hcard, -, huniq⟩, h0, h1⟩ := hF
  have hpair : F.filter (fun c => c.1 = p) = ({(p, 0), (p, 1)} : Finset (ℕ × ℤ)) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      rw [Finset.mem_insert, Finset.mem_singleton] at hc
      rw [Finset.mem_filter]
      rcases hc with rfl | rfl
      · exact ⟨h0, rfl⟩
      · exact ⟨h1, rfl⟩
    · exact le_of_eq (by rw [hcard, Finset.card_pair (by simp)])
  have hsq : ∀ c ∈ F, p ∣ c.1 → ¬ p ∣ c.1 / p := fun c hc hpc =>
    E7R3H3.core_not_dvd p c.1 hp (hmod c hc).2.2 hpc
  have hcorecop : ∀ c ∈ F, Nat.Coprime (if p ∣ c.1 then c.1 / p else c.1) p := by
    intro c hc
    split_ifs with hpc
    · exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr (hsq c hc hpc)).symm
    · exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpc).symm
  have hMp : IsCoprime
      ((∏ c ∈ F, (if p ∣ c.1 then c.1 / p else c.1) : ℕ) : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.prod_left hcorecop)
  have hcoreM : ∀ c ∈ F, (((if p ∣ c.1 then c.1 / p else c.1 : ℕ)) : ℤ) ∣
      ((∏ c ∈ F, (if p ∣ c.1 then c.1 / p else c.1) : ℕ) : ℤ) := fun c hc =>
    Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem (fun c : ℕ × ℤ => if p ∣ c.1 then c.1 / p else c.1) hc)
  refine ⟨F.filter (fun c => ¬ p ∣ c.1),
    fun ξ => (F.filter (fun c => p ∣ c.1 ∧ c.1 ≠ p ∧ c.2 % (p : ℤ) = (ξ.val : ℤ))).image
      (fun c => (c.1 / p, c.2)), hp, hp3, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [Finset.mem_filter] at hc
    exact ⟨(hmod c hc.1).1, (hmod c hc.1).2.1, hc.2⟩
  · intro ξ c' hc'
    obtain ⟨c, hcf, rfl⟩ := Finset.mem_image.mp hc'
    rw [Finset.mem_filter] at hcf
    obtain ⟨hc, hpc, hcp, -⟩ := hcf
    exact ⟨E7R3H3.core_gt p c.1 hp.pos (hmod c hc).1 hpc hcp,
      Odd.of_dvd_nat (hmod c hc).2.1 (Nat.div_dvd_of_dvd hpc), hsq c hc hpc⟩
  · intro ξ hξ z
    obtain ⟨a, b, hab⟩ := hMp
    have hξp : (ξ.val : ℤ) < p := by exact_mod_cast ξ.isLt
    have hξ2 : (2 : ℤ) ≤ ξ.val := by exact_mod_cast hξ
    set M : ℤ := ((∏ c ∈ F, (if p ∣ c.1 then c.1 / p else c.1) : ℕ) : ℤ) with hMdef
    have hwz : M ∣ (z + a * M * ((ξ.val : ℤ) - z)) - z := ⟨a * ((ξ.val : ℤ) - z), by ring⟩
    have hwξ : (p : ℤ) ∣ (z + a * M * ((ξ.val : ℤ) - z)) - (ξ.val : ℤ) :=
      ⟨(z - (ξ.val : ℤ)) * b, by linear_combination (-(z - (ξ.val : ℤ))) * hab⟩
    set w : ℤ := z + a * M * ((ξ.val : ℤ) - z) with hwdef
    obtain ⟨c, hc, hcw⟩ := hcov w
    by_cases hpc : p ∣ c.1
    · by_cases hcp : c.1 = p
      · exfalso
        have hcF : c ∈ F.filter (fun c => c.1 = p) := Finset.mem_filter.mpr ⟨hc, hcp⟩
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hcF
        rcases hcF with rfl | rfl
        · have hcw' : (p : ℤ) ∣ w - 0 := hcw
          have h := E7R3H3.dvd_diff hcw' hwξ
          rw [sub_zero] at h
          have := Int.le_of_dvd (by omega) h
          omega
        · have hcw' : (p : ℤ) ∣ w - 1 := hcw
          have h := E7R3H3.dvd_diff hcw' hwξ
          have := Int.le_of_dvd (by omega) h
          omega
      · right
        have hpw : (p : ℤ) ∣ w - c.2 := dvd_trans (Int.natCast_dvd_natCast.mpr hpc) hcw
        have hres : c.2 % (p : ℤ) = (ξ.val : ℤ) := by
          have hdiff : (p : ℤ) ∣ c.2 - (ξ.val : ℤ) := by
            have h := dvd_sub hwξ hpw
            rwa [show w - (ξ.val : ℤ) - (w - c.2) = c.2 - (ξ.val : ℤ) by ring] at h
          rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiff)]
          exact Int.emod_eq_of_lt (by omega) hξp
        refine ⟨(c.1 / p, c.2),
          Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hpc, hcp, hres⟩, rfl⟩, ?_⟩
        have hcM : ((c.1 / p : ℕ) : ℤ) ∣ M := by
          have h := hcoreM c hc
          rwa [if_pos hpc] at h
        have hcc : ((c.1 / p : ℕ) : ℤ) ∣ w - c.2 :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hpc)) hcw
        exact E7R3H3.dvd_diff hcc (dvd_trans hcM hwz)
    · left
      refine ⟨c, Finset.mem_filter.mpr ⟨hc, hpc⟩, ?_⟩
      have hcM : ((c.1 : ℕ) : ℤ) ∣ M := by
        have h := hcoreM c hc
        rwa [if_neg hpc] at h
      exact E7R3H3.dvd_diff hcw (dvd_trans hcM hwz)
  · intro c hc d hd hcd
    rw [Finset.mem_filter] at hc hd
    exact huniq c hc.1 d hd.1 hcd (fun h => hc.2 (by rw [h]))
  · intro ξ η c' hc' d' hd' heq
    obtain ⟨c, hcf, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨d, hdf, rfl⟩ := Finset.mem_image.mp hd'
    rw [Finset.mem_filter] at hcf hdf
    obtain ⟨hc, hpc, hcp, hcξ⟩ := hcf
    obtain ⟨hd, hpd, -, hdη⟩ := hdf
    have heq' : c.1 / p = d.1 / p := heq
    have hm : c.1 = d.1 :=
      calc c.1 = p * (c.1 / p) := (Nat.mul_div_cancel' hpc).symm
        _ = p * (d.1 / p) := by rw [heq']
        _ = d.1 := Nat.mul_div_cancel' hpd
    have hcd : c = d := huniq c hc d hd hm hcp
    subst hcd
    refine ⟨Fin.ext ?_, rfl⟩
    have h : (ξ.val : ℤ) = (η.val : ℤ) := hcξ.symm.trans hdη
    exact_mod_cast h
