import OMAStatements.S_mo_461591
import Mathlib

namespace OMA_H_S
open OMA.S_mo_461591
open scoped DirectSum

lemma fg (G : Type) [AddCommGroup G] (h : AddGroup.FG G) : HasNoNonzeroInfDiv G := by
  classical
  intro x hx
  obtain ⟨n, ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  set N : ℕ := ∏ i, p i ^ e i with hN
  have hNpos : 1 ≤ N := Finset.prod_pos (fun i _ => pow_pos (hp i).pos _)
  have kill : ∀ t : ⨁ i : ι, ZMod (p i ^ e i), N • t = 0 := by
    intro t
    refine DFinsupp.ext (fun i => ?_)
    rw [DFinsupp.smul_apply]
    show N • (t i) = 0
    have hd : p i ^ e i ∣ N := Finset.dvd_prod_of_mem (fun i => p i ^ e i) (Finset.mem_univ i)
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff N (p i ^ e i)).2 hd, zero_mul]
  apply f.injective
  rw [map_zero]
  refine Prod.ext ?_ ?_
  · refine Finsupp.ext (fun j => ?_)
    obtain ⟨z, hz⟩ : ∃ z : ℤ, z = (f x).1 j := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ := hx (N * (z.natAbs + 1)) (Nat.mul_pos hNpos (Nat.succ_pos _))
    have h1 : z = ((N * (z.natAbs + 1) : ℕ) : ℤ) * (f y).1 j := by
      have h1 := congrArg (fun g => (f g).1 j) hy
      simp only [map_nsmul, Prod.smul_fst, Finsupp.smul_apply, nsmul_eq_mul] at h1
      exact hz.trans h1.symm
    have h2 : ((z.natAbs + 1 : ℕ) : ℤ) ∣ z := by
      refine ⟨(N : ℤ) * (f y).1 j, ?_⟩
      refine h1.trans ?_
      rw [Nat.cast_mul]; ring
    have h3 := Int.natAbs_dvd_natAbs.2 h2
    rw [Int.natAbs_natCast] at h3
    show (f x).1 j = 0
    rw [← hz]
    by_contra hc
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hc) h3
    omega
  · obtain ⟨y, hy⟩ := hx N hNpos
    rw [← hy, map_nsmul, Prod.smul_snd, kill]
    rfl

lemma map_div (G H : Type) [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (x : G)
    (hx : IsInfDivisible x) : IsInfDivisible (f x) := by
  intro n hn
  obtain ⟨y, hy⟩ := hx n hn
  exact ⟨f y, by rw [← map_nsmul, hy]⟩

end OMA_H_S

open OMA_H_S OMA.S_mo_461591 in
theorem OMA.solution : type_of% @OMA.S_mo_461591.main := by
  refine ⟨?_, ?_, ?_, ?_, map_div, ?_, ?_, ?_, ?_⟩
  · intro G _ h
    exact ⟨fg G h, fun x hx _ => fg G h x hx⟩
  · intro G H _ _ f hf hH x hx
    apply hf
    rw [map_zero]
    exact hH _ (map_div G H f x hx)
  · intro G H _ _ f hf h
    have : AddGroup.FG H := AddGroup.fg_of_surjective hf
    exact ⟨this, fg H this⟩
  · intro G Q _ _ f hf hk hQ
    have : AddGroup.FG G := by
      rw [← Module.Finite.iff_addGroup_fg]
      refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker f.toIntLinearMap ?_ ?_⟩
      · rw [Submodule.map_top, LinearMap.range_eq_top.2 (show Function.Surjective f.toIntLinearMap from hf)]
        have : Module.Finite ℤ Q := Module.Finite.iff_addGroup_fg.2 hQ
        exact Module.Finite.fg_top
      · rw [top_inf_eq]
        have e : LinearMap.ker f.toIntLinearMap = AddSubgroup.toIntSubmodule f.ker := by
          ext; simp [AddMonoidHom.mem_ker]
        rw [e, Submodule.fg_iff_addSubgroup_fg]
        exact (AddGroup.fg_iff_addSubgroup_fg _).1 hk
    exact ⟨this, fg G this⟩
  · intro k _ _
    have h : ∀ x : k, IsInfDivisible x := by
      intro x n hn
      have : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact ⟨x / n, by rw [nsmul_eq_mul, mul_div_cancel₀ _ this]⟩
    exact ⟨h, fun c => one_ne_zero (c 1 (h 1))⟩
  · have h : ∀ z : ℂˣ, IsInfDivisibleMul z := by
      intro z n hn
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (show 0 < n by omega)
      have w0 : w ≠ 0 := by
        rintro rfl
        rw [zero_pow (by omega)] at hw
        exact z.ne_zero hw.symm
      exact ⟨Units.mk0 w w0, Units.ext (by simpa using hw)⟩
    refine ⟨h, ?_, by simp, h _⟩
    intro c
    have := congrArg Units.val c
    norm_num at this
  · have h0 : (QuotientAddGroup.mk (1/2 : ℚ) : QModZ) ≠ 0 := by
      rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      rintro ⟨k, hk⟩
      rw [zsmul_eq_mul, mul_one] at hk
      have : ((2 * k : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; rw [hk]; norm_num
      have := Int.cast_injective this
      omega
    have h2 : 2 • (QuotientAddGroup.mk (1/2 : ℚ) : QModZ) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
      exact ⟨1, by norm_num⟩
    have hd : IsInfDivisible (QuotientAddGroup.mk (1/2 : ℚ) : QModZ) := by
      intro n hn
      have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      refine ⟨QuotientAddGroup.mk ((1/2 : ℚ) / n), ?_⟩
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ this]
    exact ⟨_, h0, h2, hd, fun c => h0 (c _ hd ⟨2, by norm_num, h2⟩)⟩
  · refine ⟨fg ℤ inferInstance, ?_, ?_⟩
    · intro d hd x hx
      obtain ⟨y, hy⟩ := hx d hd
      rw [← hy, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · intro k _ p hp _ c
      obtain ⟨y, hy⟩ := c p hp.pos
      rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul] at hy
      exact zero_ne_one hy
