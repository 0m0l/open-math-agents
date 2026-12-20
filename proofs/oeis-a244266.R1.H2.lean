import OMAReductions.R_oeis_a244266_R1
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factorial.Basic

open Finset

namespace OMA.Proof_oeis_a244266_R1_H2

private lemma two_pow_ne_add_two_pow {r i j : ℕ} (hij : i < j) :
    2 ^ (r + 1) ≠ 2 ^ i + 2 ^ j := by
  intro heq
  set d := j - i - 1
  have hd : j = i + (d + 1) := by omega
  have hfac : 2 ^ i + 2 ^ j = 2 ^ i * (1 + 2 ^ (d + 1)) := by
    rw [hd, pow_add]
    ring
  rw [hfac] at heq
  have hdvd : 1 + 2 ^ (d + 1) ∣ 2 ^ (r + 1) := ⟨2 ^ i, by linarith⟩
  have hodd : Nat.Coprime 2 (1 + 2 ^ (d + 1)) := by
    rw [Nat.coprime_two_left, Nat.odd_iff, pow_succ]
    omega
  have hcop : Nat.Coprime (2 ^ (r + 1)) (1 + 2 ^ (d + 1)) := hodd.pow_left (r + 1)
  have h1 : 1 + 2 ^ (d + 1) = 1 :=
    Nat.dvd_one.mp (hcop.symm.dvd_of_dvd_mul_left (show 1 + 2 ^ (d + 1) ∣ 2 ^ (r + 1) * 1 by simpa using hdvd))
  have hge : 2 ≤ 2 ^ (d + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma exists_good_residue (S : Finset ℕ) (p : ℕ) (hp : S.card < p) :
    ∃ r < p, ∀ x ∈ S, ¬ p ∣ r + x := by
  classical
  let bad := S.image (fun x => (p - x % p) % p)
  have hcard : bad.card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact (Finset.card_image_le).trans_lt hp
  have hne : (Finset.range p \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.range p ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨r, hr⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_range] at hr
  refine ⟨r, hr.1, ?_⟩
  intro x hx hdvd
  apply hr.2
  rw [Finset.mem_image]
  refine ⟨x, hx, ?_⟩
  have hp0 : 0 < p := by omega
  have hxm : x % p < p := Nat.mod_lt x hp0
  have hmod0 : (r + x) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hrx : (r + x % p) % p = 0 := by
    rw [Nat.add_mod_mod, hmod0]
  by_cases hx0 : x % p = 0
  · rw [hx0, Nat.add_zero, Nat.mod_eq_of_lt hr.1] at hrx
    rw [hx0, Nat.sub_zero, Nat.mod_self, hrx]
  · have hsum : r + x % p = p := by
      have hpos : 0 < r + x % p := by omega
      have hlt2 : r + x % p < 2 * p := by omega
      obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hrx
      have hc1 : c = 1 := by nlinarith
      subst hc1
      omega
    have hsub : p - x % p = r := by omega
    rw [hsub, Nat.mod_eq_of_lt hr.1]

private lemma not_dvd_sub_add {p u x : ℕ} (hu : u < p) (hx : x < p) (hne : x ≠ u) :
    ¬ p ∣ (p - u) + x := by
  rintro ⟨c, hc⟩
  by_cases hlt : x < u
  · have hpos : 0 < (p - u) + x := by omega
    have hltp : (p - u) + x < p := by omega
    rcases c with _ | _ <;> nlinarith
  · have hgt : p < (p - u) + x := by omega
    have hlt2 : (p - u) + x < 2 * p := by omega
    rcases c with _ | _ | _ <;> nlinarith

private lemma not_sq_dvd_sub_add {p u z : ℕ} (hp : 2 < p) (hu : u < p) (hz : z < p) :
    ¬ p ^ 2 ∣ (p - u) + z := by
  rintro ⟨c, hc⟩
  have hpos : 0 < (p - u) + z := by omega
  have h1 : p - u ≤ p := Nat.sub_le p u
  have hlt : (p - u) + z < p ^ 2 := by nlinarith
  rcases c with _ | _ <;> nlinarith

theorem h2_proof : OMA.R_oeis_a244266_R1.H2 := by
  classical
  intro k hk
  let B : ℕ := k + k * k + 2
  let M : ℕ := 4 * B.factorial
  have hMpos : 0 < M := by
    have hf : 0 < B.factorial := Nat.factorial_pos B
    dsimp [M]
    omega
  let H : Finset ℕ := (Finset.range k).image (fun i => M * 2 ^ i)
  let T : Finset ℕ := H.offDiag.image (fun ab => (ab.1 + ab.2) / 2)
  let D : ℕ := M * 2 ^ k
  let q : ℕ → ℕ := fun u => Nat.nth Nat.Prime (D + 1 + u)
  let F : ℕ := q D
  have hq_prime : ∀ u, (q u).Prime := fun u =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (D + 1 + u)
  have hq_strict : StrictMono q :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp (fun _ _ h => by omega)
  have hq_gt : ∀ u, D < q u := by
    intro u
    have hle : D + 1 + u ≤ q u := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (D + 1 + u)
    omega
  have hHcard : H.card = k := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range k
    · intro i j hij
      have hpow : 2 ^ i = 2 ^ j := Nat.eq_of_mul_eq_mul_left hMpos hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt) hpow
      · exact ne_of_lt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) hgt) hpow.symm
  have hH_le_D : ∀ h ∈ H, h ≤ D := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨i, hi, rfl⟩
    have hik : i ≤ k := Nat.le_of_lt (Finset.mem_range.mp hi)
    exact Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by norm_num) hik)
  have hH_dvd4 : ∀ h ∈ H, 4 ∣ h := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨i, _, rfl⟩
    exact ⟨B.factorial * 2 ^ i, by dsimp [M]; ring⟩
  have hT_le_D : ∀ z ∈ T, z ≤ D := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    have ha := hH_le_D a (Finset.mem_offDiag.mp hab).1
    have hb := hH_le_D b (Finset.mem_offDiag.mp hab).2.1
    omega
  have hT_dvd2 : ∀ z ∈ T, 2 ∣ z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    obtain ⟨a', ha'⟩ := hH_dvd4 a (Finset.mem_offDiag.mp hab).1
    obtain ⟨b', hb'⟩ := hH_dvd4 b (Finset.mem_offDiag.mp hab).2.1
    refine ⟨a' + b', ?_⟩
    omega
  have hT_card : T.card ≤ k * k := by
    calc T.card ≤ H.offDiag.card := Finset.card_image_le
    _ = H.card * H.card - H.card := Finset.offDiag_card H
    _ ≤ k * k := by rw [hHcard]; exact Nat.sub_le _ _
  have hUT_card : (H ∪ T).card ≤ k + k * k := by
    calc (H ∪ T).card ≤ H.card + T.card := Finset.card_union_le H T
    _ ≤ k + k * k := by omega
  have hDisj : Disjoint H T := by
    rw [Finset.disjoint_left]
    intro x hxH hxT
    rcases Finset.mem_image.mp hxH with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp hxT with ⟨⟨a, b⟩, hab, hxeq⟩
    have hab' := Finset.mem_offDiag.mp hab
    rcases Finset.mem_image.mp hab'.1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hab'.2.1 with ⟨j, _, rfl⟩
    have hij_ne : i ≠ j := fun h => hab'.2.2 (by rw [h])
    have heven : 2 ∣ M * 2 ^ i + M * 2 ^ j := by
      have ha4 : 4 ∣ M * 2 ^ i := ⟨B.factorial * 2 ^ i, by dsimp [M]; ring⟩
      have hb4 : 4 ∣ M * 2 ^ j := ⟨B.factorial * 2 ^ j, by dsimp [M]; ring⟩
      omega
    have h2 : 2 * (M * 2 ^ r) = M * 2 ^ i + M * 2 ^ j := by
      dsimp only at hxeq
      rw [← hxeq, Nat.mul_div_cancel' heven]
    have hpow : M * 2 ^ (r + 1) = M * (2 ^ i + 2 ^ j) := by
      rw [pow_succ]; linarith
    have hcancel : 2 ^ (r + 1) = 2 ^ i + 2 ^ j := Nat.eq_of_mul_eq_mul_left hMpos hpow
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact two_pow_ne_add_two_pow hlt hcancel
    · exact two_pow_ne_add_two_pow hgt (hcancel.trans (add_comm _ _))
  have hB_dvd_M : ∀ p : ℕ, p.Prime → p ≤ B → p ∣ M := by
    intro p hp hpB
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpB) 4
  let v : ℕ → ℕ := fun p =>
    if h1 : ∃ u ≤ D, u ∉ H ∧ p = q u then
      p - Classical.choose h1
    else if h2 : B < p then
      Classical.choose (exists_good_residue (H ∪ T) p (by omega))
    else
      1
  refine ⟨H, T, D, F, v, by omega, hDisj, ?_, fun h hh => ⟨hH_le_D h hh, hH_dvd4 h hh⟩, ?_, ?_⟩
  · intro p hp
    by_cases h1 : ∃ u ≤ D, u ∉ H ∧ p = q u
    · have hv : v p = p - Classical.choose h1 := by simp [v, h1]
      obtain ⟨huD, huH, hpq⟩ := Classical.choose_spec h1
      have hup : Classical.choose h1 < p := by
        have := hq_gt (Classical.choose h1)
        omega
      have hp2 : 2 < p := by
        have hD4 : 4 ≤ D := by
          have hf1 : 1 ≤ B.factorial := Nat.factorial_pos B
          have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          have hM4 : 4 ≤ M := by dsimp [M]; nlinarith
          dsimp [D]; nlinarith
        have := hq_gt (Classical.choose h1)
        omega
      rw [hv]
      constructor
      · intro h hh
        have hhp : h < p := lt_of_le_of_lt (hH_le_D h hh) (by rw [hpq]; exact hq_gt _)
        have hne : h ≠ Classical.choose h1 := fun heq => huH (heq ▸ hh)
        exact not_dvd_sub_add hup hhp hne
      · intro z hz
        have hzp : z < p := lt_of_le_of_lt (hT_le_D z hz) (by rw [hpq]; exact hq_gt _)
        exact not_sq_dvd_sub_add hp2 hup hzp
    · by_cases h2 : B < p
      · have hv : v p = Classical.choose (exists_good_residue (H ∪ T) p (by omega)) := by
          simp [v, h1, h2]
        have hspec := Classical.choose_spec (exists_good_residue (H ∪ T) p (by omega))
        rw [hv]
        constructor
        · intro h hh
          exact hspec.2 h (Finset.mem_union_left T hh)
        · intro z hz hdvd
          have hpz : p ∣ Classical.choose (exists_good_residue (H ∪ T) p (by omega)) + z :=
            dvd_trans ⟨p, sq p⟩ hdvd
          exact hspec.2 z (Finset.mem_union_right H hz) hpz
      · have hv : v p = 1 := by simp [v, h1, h2]
        have hpB : p ≤ B := by omega
        have hpM : p ∣ M := hB_dvd_M p hp hpB
        rw [hv]
        constructor
        · intro h hh hdvd
          rcases Finset.mem_image.mp hh with ⟨i, _, rfl⟩
          have hph : p ∣ M * 2 ^ i := dvd_mul_of_dvd_left hpM _
          have hp1 : p ∣ 1 := (Nat.dvd_add_left hph).mp hdvd
          exact hp.not_dvd_one hp1
        · intro z hz hdvd
          have hpz1 : p ∣ 1 + z := dvd_trans ⟨p, sq p⟩ hdvd
          have hpz : p ∣ z := by
            by_cases hp2 : p = 2
            · subst hp2; exact hT_dvd2 z hz
            · rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
              have ha' := (Finset.mem_offDiag.mp hab).1
              have hb' := (Finset.mem_offDiag.mp hab).2.1
              have hpa : p ∣ a := by
                rcases Finset.mem_image.mp ha' with ⟨i, _, rfl⟩
                exact dvd_mul_of_dvd_left hpM _
              have hpb : p ∣ b := by
                rcases Finset.mem_image.mp hb' with ⟨j, _, rfl⟩
                exact dvd_mul_of_dvd_left hpM _
              have heven : 2 ∣ a + b := by
                obtain ⟨a', ha4⟩ := hH_dvd4 a ha'
                obtain ⟨b', hb4⟩ := hH_dvd4 b hb'
                omega
              have hp2z : p ∣ 2 * ((a + b) / 2) := by
                rw [Nat.mul_div_cancel' heven]
                exact dvd_add hpa hpb
              rcases hp.dvd_mul.mp hp2z with h2d | hzd
              · exfalso
                have := Nat.le_of_dvd (by norm_num) h2d
                have := hp.two_le
                omega
              · exact hzd
          have hp1 : p ∣ 1 := (Nat.dvd_add_left hpz).mp hpz1
          exact hp.not_dvd_one hp1
  · intro u huD huH
    refine ⟨q u, hq_prime u, hq_strict.monotone huD, ?_⟩
    have h1 : ∃ u' ≤ D, u' ∉ H ∧ q u = q u' := ⟨u, huD, huH, rfl⟩
    have hchoose : Classical.choose h1 = u :=
      hq_strict.injective (Classical.choose_spec h1).2.2.symm
    have hv : v (q u) = q u - u := by
      simp [v, h1, hchoose]
    rw [hv, Nat.sub_add_cancel (le_of_lt (lt_of_le_of_lt huD (hq_gt u)))]
  · intro a ha b hb hab
    refine ⟨(a + b) / 2, Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩, ?_, ?_⟩
    · obtain ⟨a', ha'⟩ := hH_dvd4 a ha
      obtain ⟨b', hb'⟩ := hH_dvd4 b hb
      omega
    · obtain ⟨a', ha'⟩ := hH_dvd4 a ha
      obtain ⟨b', hb'⟩ := hH_dvd4 b hb
      refine ⟨a' + b', ?_⟩
      omega

end OMA.Proof_oeis_a244266_R1_H2

theorem OMA.solution : OMA.R_oeis_a244266_R1.H2 :=
  OMA.Proof_oeis_a244266_R1_H2.h2_proof
