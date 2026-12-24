import OMAStatements.S_arxiv_2106_02518
import Mathlib

-- ID: arxiv-2106.02518
-- UTC: 2026-12-22T18:42:29Z
-- SHA: 11a5c934473110dcf2629b93e6018886900e22cd
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02518.main := by
  intro J V₁ V V₂ _ _ _ _ _ _ _ _ i q hi hq he I N _ A B C hA hC
  have left (j : J) (x : V₁) : B j (i x) = i (A j x) :=
    DFunLike.congr_fun (hA j) x
  have right (j : J) (x : V) : C j (q x) = q (B j x) :=
    DFunLike.congr_fun (hC j) x
  have lp (j : J) (x : V₁) (n : ℕ) : (B j ^ n) (i x) = i ((A j ^ n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, left]
  have rp (j : J) (x : V) (n : ℕ) : (C j ^ n) (q x) = q ((B j ^ n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, right]
  constructor
  · rintro ⟨hb, hn⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro j hj
      have inj : Function.Injective (A j) := by
        intro x y h
        apply hi
        apply (hb j hj).1
        rw [left, left, h]
      exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
    · intro j hj
      obtain ⟨n, e⟩ := hn j hj
      refine ⟨n, ?_⟩
      apply LinearMap.ext
      intro x
      apply hi
      rw [← lp, e]
      simp
    · intro j hj
      have sur : Function.Surjective (C j) := by
        intro z
        obtain ⟨y, rfl⟩ := hq z
        obtain ⟨x, rfl⟩ := (hb j hj).2 y
        exact ⟨q x, right j x⟩
      exact ⟨LinearMap.injective_iff_surjective.mpr sur, sur⟩
    · intro j hj
      obtain ⟨n, e⟩ := hn j hj
      refine ⟨n, ?_⟩
      apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := hq z
      rw [rp, e]
      simp
  · rintro ⟨⟨ha, han⟩, hc, hcn⟩
    constructor
    · intro j hj
      constructor
      · intro x y h
        have hqxy : q (x - y) = 0 := by
          apply (hc j hj).1
          rw [right, map_sub, h, sub_self, map_zero, map_zero]
        obtain ⟨u, hu⟩ := (he _).mp hqxy
        have hu0 : u = 0 := by
          apply (ha j hj).1
          apply hi
          rw [← left, hu, map_sub, h, sub_self, map_zero, map_zero]
        rw [hu0, map_zero] at hu
        exact sub_eq_zero.mp hu.symm
      · intro y
        obtain ⟨z, hz⟩ := (hc j hj).2 (q y)
        obtain ⟨x, rfl⟩ := hq z
        rw [right] at hz
        obtain ⟨u, hu⟩ := (he (y - B j x)).mp (by rw [map_sub, hz, sub_self])
        obtain ⟨v, rfl⟩ := (ha j hj).2 u
        exact ⟨i v + x, by rw [map_add, left, hu, sub_add_cancel]⟩
    · intro j hj
      obtain ⟨m, hm⟩ := han j hj
      obtain ⟨n, hn⟩ := hcn j hj
      refine ⟨m + n, ?_⟩
      apply LinearMap.ext
      intro x
      have hx : q ((B j ^ n) x) = 0 := by rw [← rp, hn]; rfl
      obtain ⟨u, hu⟩ := (he _).mp hx
      rw [pow_add, Module.End.mul_apply, ← hu, lp, hm]
      simp
