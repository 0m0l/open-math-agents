import OMAStatements.S_mo_469231
import Mathlib
-- Credit: @pankajarm
namespace OMA.X148W5A

open OMA.S_mo_469231

theorem frob_of_sep (A : Type) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    (lam : A →ₗ[ℚ] ℚ) (h : ∀ v : A, v ≠ 0 → ∃ u : A, lam (u * v) ≠ 0) : IsFrobeniusAlg A := by
  let B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ := (LinearMap.mul ℚ A).compr₂ lam
  have hB : ∀ u v, B u v = lam (u * v) := fun u v => rfl
  have hfi : Function.Injective B.flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    obtain ⟨u, hu⟩ := h v hne
    have := LinearMap.congr_fun hv u
    simp only [LinearMap.flip_apply, LinearMap.zero_apply, hB] at this
    exact hu this
  have hrk : Module.finrank ℚ A = Module.finrank ℚ (Module.Dual ℚ A) :=
    (Subspace.dual_finrank_eq).symm
  have hfs : Function.Surjective B.flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk).mp hfi
  have hi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [← Module.forall_dual_apply_eq_zero_iff ℚ]
    intro φ
    obtain ⟨v, rfl⟩ := hfs φ
    simp only [LinearMap.flip_apply]
    rw [hu]; rfl
  have hs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk).mp hi
  exact ⟨lam, LinearEquiv.ofBijective B ⟨hi, hs⟩, fun u v => rfl⟩

theorem span_top {r : FreeAlgebra ℚ (Fin 2) → FreeAlgebra ℚ (Fin 2) → Prop}
    (S : Submodule ℚ (RingQuot r)) (h1 : (1 : RingQuot r) ∈ S)
    (hg : ∀ i : Fin 2, ∀ s ∈ S, RingQuot.mkAlgHom ℚ r (FreeAlgebra.ι ℚ i) * s ∈ S) :
    S = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ r z
  suffices H : ∀ s ∈ S, RingQuot.mkAlgHom ℚ r a * s ∈ S by simpa using H 1 h1
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    intro s hs
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact S.smul_mem c hs
  | grade1 i => exact hg i
  | mul a b ha hb =>
    intro s hs
    rw [map_mul, mul_assoc]
    exact ha _ (hb s hs)
  | add a b ha hb =>
    intro s hs
    rw [map_add, add_mul]
    exact S.add_mem (ha s hs) (hb s hs)

/-! ## Part 1 -/

section dihedral

variable (m : ℕ)

noncomputable def xg : DihedralAlg m := RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 0)
noncomputable def yg : DihedralAlg m := RingQuot.mkAlgHom ℚ (DihedralRel m) (FreeAlgebra.ι ℚ 1)

theorem xg_sq : xg m * xg m = 0 := by
  have := RingQuot.mkAlgHom_rel ℚ (DihedralRel.x_sq (m := m))
  simpa [xg, yg, map_pow, pow_two] using this

theorem yg_sq : yg m * yg m = 0 := by
  have := RingQuot.mkAlgHom_rel ℚ (DihedralRel.y_sq (m := m))
  simpa [xg, yg, map_pow, pow_two] using this

theorem sum_pow_zero : (xg m + yg m) ^ m = 0 := by
  have := RingQuot.mkAlgHom_rel ℚ (DihedralRel.sum_pow (m := m))
  simpa [xg, yg, map_pow] using this

noncomputable def ab : ℕ → DihedralAlg m × DihedralAlg m
  | 0 => (1, 1)
  | k + 1 => (xg m * (ab k).2, yg m * (ab k).1)

theorem ab_sum (k : ℕ) : (xg m + yg m) ^ (k + 1) = (ab m (k + 1)).1 + (ab m (k + 1)).2 := by
  induction k with
  | zero => simp [ab]
  | succ k ih =>
    rw [pow_succ', ih]
    simp only [ab]
    rw [add_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      xg_sq, yg_sq]
    simp only [zero_mul, zero_add, add_zero]

theorem ab_cancel (hm : 1 ≤ m) : (ab m m).2 = -(ab m m).1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have := ab_sum (k + 1) k
  rw [sum_pow_zero] at this
  exact eq_neg_of_add_eq_zero_right this.symm

end dihedral

end OMA.X148W5A

namespace OMA.X148W5A

open OMA.S_mo_469231

section dihedral2

variable (m : ℕ)

noncomputable def Xop : Module.End ℚ (ℤ → ℚ) where
  toFun f k := if 1 ≤ k ∧ k ≤ (m : ℤ) then f (1 - k) else 0
  map_add' f g := by ext k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

noncomputable def Yop : Module.End ℚ (ℤ → ℚ) where
  toFun f k := if 1 - (m : ℤ) ≤ k ∧ k ≤ -1 then f (-k - 1) else if k = m then -f (m - 1) else 0
  map_add' f g := by ext k; simp only [Pi.add_apply]; split_ifs <;> simp; ring
  map_smul' c f := by ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem Xop_apply (f : ℤ → ℚ) (k : ℤ) :
    Xop m f k = if 1 ≤ k ∧ k ≤ (m : ℤ) then f (1 - k) else 0 := rfl

theorem Yop_apply (f : ℤ → ℚ) (k : ℤ) :
    Yop m f k = if 1 - (m : ℤ) ≤ k ∧ k ≤ -1 then f (-k - 1) else if k = m then -f (m - 1) else 0 :=
  rfl

theorem Xop_sq : Xop m * Xop m = 0 := by
  ext f k
  simp only [Module.End.mul_apply, Xop_apply, LinearMap.zero_apply, Pi.zero_apply]
  split_ifs <;> first | rfl | omega

theorem Yop_sq : Yop m * Yop m = 0 := by
  ext f k
  simp only [Module.End.mul_apply, Yop_apply, LinearMap.zero_apply, Pi.zero_apply]
  split_ifs <;> first | rfl | omega

theorem T_supp (hm : 1 ≤ m) (g : ℤ → ℚ) (k : ℤ) (hk : k < 1 - (m : ℤ) ∨ (m : ℤ) < k) :
    (Xop m + Yop m) g k = 0 := by
  simp only [LinearMap.add_apply, Pi.add_apply, Xop_apply, Yop_apply]
  split_ifs <;> first | (simp; done) | (exfalso; omega)

theorem T_step (hm : 1 ≤ m) (j : ℕ) (hj : j + 1 ≤ m) (g : ℤ → ℚ)
    (h1 : ∀ k : ℤ, -(j : ℤ) < k → k < j → g k = 0) (h2 : j < m → g j = g (-j)) :
    (∀ k : ℤ, -((j + 1 : ℕ) : ℤ) < k → k < ((j + 1 : ℕ) : ℤ) → (Xop m + Yop m) g k = 0) ∧
    (j + 1 < m → (Xop m + Yop m) g ((j + 1 : ℕ) : ℤ) = (Xop m + Yop m) g (-((j + 1 : ℕ) : ℤ))) ∧
    (j + 1 = m → (Xop m + Yop m) g m = 0) := by
  have h2' := h2 (by omega)
  refine ⟨fun k hk1 hk2 => ?_, fun hjm => ?_, fun hjm => ?_⟩
  · simp only [LinearMap.add_apply, Pi.add_apply, Xop_apply, Yop_apply]
    push_cast at hk1 hk2
    split_ifs <;> first | (simp; done) | (exfalso; omega) |
      (rw [h1 _ (by omega) (by omega)]; simp)
  · simp only [LinearMap.add_apply, Pi.add_apply, Xop_apply, Yop_apply]
    push_cast
    split_ifs <;> first | omega | skip
    have e1 : (1 : ℤ) - (j + 1) = -j := by ring
    have e2 : -(-((j : ℤ) + 1)) - 1 = j := by ring
    rw [e1, e2, h2']; simp
  · subst hjm
    simp only [LinearMap.add_apply, Pi.add_apply, Xop_apply, Yop_apply]
    push_cast
    split_ifs <;> first | omega | skip
    have e1 : (1 : ℤ) - (j + 1) = -j := by ring
    have e2 : ((j : ℤ) + 1) - 1 = j := by ring
    rw [e1, e2, h2']; simp

theorem T_pow (hm : 1 ≤ m) : (Xop m + Yop m) ^ m = 0 := by
  ext f k
  have key : ∀ j : ℕ, j ≤ m → (∀ k : ℤ, -(j : ℤ) < k → k < j → ((Xop m + Yop m) ^ j) f k = 0) ∧
      (j < m → ((Xop m + Yop m) ^ j) f j = ((Xop m + Yop m) ^ j) f (-j)) ∧
      (1 ≤ j → j = m → ((Xop m + Yop m) ^ j) f m = 0) := by
    intro j
    induction j with
    | zero => intro _; refine ⟨fun k h1 h2 => by omega, fun _ => by simp, fun h => by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨i1, i2, -⟩ := ih (by omega)
      obtain ⟨s1, s2, s3⟩ := T_step m hm j hj _ i1 i2
      rw [pow_succ', Module.End.mul_apply]
      exact ⟨s1, s2, fun _ => s3⟩
  obtain ⟨k1, -, k3⟩ := key m le_rfl
  simp only [LinearMap.zero_apply, Pi.zero_apply]
  rcases lt_trichotomy k m with h | h | h
  · by_cases h' : -(m : ℤ) < k
    · exact k1 k h' h
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ', Module.End.mul_apply]
      exact T_supp _ hm _ _ (by push_cast at h'; omega)
  · subst h; exact k3 hm rfl
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ', Module.End.mul_apply]
    exact T_supp _ hm _ _ (by omega)

end dihedral2

end OMA.X148W5A

namespace OMA.X148W5A

open OMA.S_mo_469231

section dihedral3

variable (m : ℕ)

noncomputable def rho (hm : 1 ≤ m) : DihedralAlg m →ₐ[ℚ] Module.End ℚ (ℤ → ℚ) :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ (fun i => if i = 0 then Xop m else Yop m), by
    intro a b h
    cases h with
    | x_sq => simp [pow_two, Xop_sq]
    | y_sq => simp [pow_two, Yop_sq]
    | sum_pow => simp [T_pow m hm]⟩

theorem rho_x (hm : 1 ≤ m) : rho m hm (xg m) = Xop m := by
  simp [rho, xg]

theorem rho_y (hm : 1 ≤ m) : rho m hm (yg m) = Yop m := by
  simp [rho, yg]

def dl (n : ℤ) : ℤ → ℚ := fun k => if k = n then 1 else 0

theorem Xop_dl (n : ℤ) (h1 : n ≤ 0) (h2 : 1 - n ≤ m) : Xop m (dl n) = dl (1 - n) := by
  ext k; simp only [Xop_apply, dl]; split_ifs <;> first | rfl | omega

theorem Yop_dl (n : ℤ) (h1 : 0 ≤ n) (h2 : n + 2 ≤ m) : Yop m (dl n) = dl (-n - 1) := by
  ext k; simp only [Yop_apply, dl]; split_ifs <;> first | rfl | omega

theorem c_ab (hm : 1 ≤ m) (k : ℕ) :
    (k ≤ m → rho m hm (ab m k).1 (dl 0) = dl k) ∧
    (k + 1 ≤ m → rho m hm (ab m k).2 (dl 0) = dl (-(k : ℤ))) := by
  induction k with
  | zero => simp [ab]
  | succ k ih =>
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · simp only [ab, map_mul, rho_x, Module.End.mul_apply]
      rw [ih.2 (by omega), Xop_dl m _ (by omega) (by omega)]
      congr 1; push_cast; ring
    · simp only [ab, map_mul, rho_y, Module.End.mul_apply]
      rw [ih.1 (by omega), Yop_dl m _ (by omega) (by omega)]
      congr 1; push_cast; ring

noncomputable def wd (n : ℤ) : DihedralAlg m :=
  if 0 ≤ n then (ab m n.toNat).1 else (ab m (-n).toNat).2

theorem wd_pos (k : ℕ) : wd m k = (ab m k).1 := by simp [wd]

theorem wd_neg (k : ℕ) : wd m (-(k : ℤ)) = (ab m k).2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [wd, ab]
  · have : ¬ (0 ≤ -(k : ℤ)) := by omega
    simp only [wd, this, if_false, neg_neg, Int.toNat_natCast]

noncomputable def Sset : Finset ℤ := Finset.Icc (1 - (m : ℤ)) m

theorem c_wd (hm : 1 ≤ m) (n : ℤ) (hn : n ∈ Sset m) : rho m hm (wd m n) (dl 0) = dl n := by
  simp only [Sset, Finset.mem_Icc] at hn
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [wd_pos]; exact (c_ab m hm k).1 (by omega)
  · rw [wd_neg]; exact (c_ab m hm k).2 (by omega)

theorem x_wd (hm : 1 ≤ m) (n : ℤ) (hn : n ∈ Sset m) :
    xg m * wd m n ∈ Submodule.span ℚ (Set.range fun i : Sset m => wd m i) := by
  simp only [Sset, Finset.mem_Icc] at hn
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : xg m * wd m ((0 : ℕ) : ℤ) = wd m ((1 : ℕ) : ℤ) := by
        rw [wd_pos, wd_pos]; simp [ab]
      rw [this]
      exact Submodule.subset_span ⟨⟨_, by simp [Sset]; omega⟩, rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [wd_pos]; simp only [ab]
      rw [← mul_assoc, xg_sq, zero_mul]
      exact Submodule.zero_mem _
  · have : xg m * wd m (-(k : ℤ)) = wd m ((k + 1 : ℕ) : ℤ) := by
      rw [wd_pos, wd_neg]; simp [ab]
    rw [this]
    exact Submodule.subset_span ⟨⟨_, by simp [Sset]; omega⟩, rfl⟩

theorem y_wd (hm : 1 ≤ m) (n : ℤ) (hn : n ∈ Sset m) :
    yg m * wd m n ∈ Submodule.span ℚ (Set.range fun i : Sset m => wd m i) := by
  simp only [Sset, Finset.mem_Icc] at hn
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rcases lt_trichotomy (k + 1) m with h | h | h
    · have : yg m * wd m (k : ℤ) = wd m (-((k + 1 : ℕ) : ℤ)) := by
        rw [wd_pos, wd_neg]; simp [ab]
      rw [this]
      exact Submodule.subset_span ⟨⟨_, by simp only [Sset, Finset.mem_Icc]; push_cast; omega⟩, rfl⟩
    · have : yg m * wd m (k : ℤ) = -wd m (m : ℤ) := by
        rw [wd_pos, wd_pos, ← ab_cancel m hm, ← h]; simp [ab]
      rw [this]
      exact Submodule.neg_mem _ (Submodule.subset_span
        ⟨⟨(m : ℤ), by simp only [Sset, Finset.mem_Icc]; constructor <;> omega⟩, rfl⟩)
    · have hk : k = m := by omega
      rw [hk, wd_pos]
      have hy : ∀ j, yg m * (ab m (j + 1)).2 = 0 := fun j => by
        simp only [ab]; rw [← mul_assoc, yg_sq, zero_mul]
      have h0 := hy (m - 1)
      rw [Nat.sub_add_cancel hm] at h0
      have hs : (ab m m).1 + (ab m m).2 = 0 := by
        have := ab_sum m (m - 1)
        rw [Nat.sub_add_cancel hm, sum_pow_zero] at this
        exact this.symm
      have h1 : yg m * (ab m m).1 = 0 := by
        calc yg m * (ab m m).1 = yg m * (ab m m).1 + yg m * (ab m m).2 := by rw [h0, add_zero]
          _ = yg m * ((ab m m).1 + (ab m m).2) := (mul_add _ _ _).symm
          _ = 0 := by rw [hs, mul_zero]
      rw [h1]
      exact Submodule.zero_mem _
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : yg m * wd m (-((0 : ℕ) : ℤ)) = wd m (-((1 : ℕ) : ℤ)) := by
        rw [wd_neg, wd_neg]; simp [ab]
      rcases Nat.lt_or_ge 1 m with h | h
      · rw [this]
        exact Submodule.subset_span ⟨⟨_, by simp [Sset]; omega⟩, rfl⟩
      · have hm1 : m = 1 := by omega
        subst hm1
        have h2 : yg 1 * wd 1 (-((0 : ℕ) : ℤ)) = -wd 1 ((1 : ℕ) : ℤ) := by
          rw [this, wd_neg, wd_pos, ab_cancel 1 le_rfl]
        rw [h2]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨_, by simp [Sset]⟩, rfl⟩)
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [wd_neg]; simp only [ab]
      rw [← mul_assoc, yg_sq, zero_mul]
      exact Submodule.zero_mem _

theorem wd_span (hm : 1 ≤ m) :
    Submodule.span ℚ (Set.range fun i : Sset m => wd m i) = ⊤ := by
  apply span_top
  · have : (1 : DihedralAlg m) = wd m ((0 : ℕ) : ℤ) := by rw [wd_pos]; rfl
    rw [this]
    exact Submodule.subset_span ⟨⟨_, by simp [Sset]; omega⟩, rfl⟩
  · intro i s hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨n, hn⟩, rfl⟩ := hx
      fin_cases i
      · exact x_wd m hm n hn
      · exact y_wd m hm n hn
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

end dihedral3

end OMA.X148W5A

namespace OMA.X148W5A

open OMA.S_mo_469231

section dihedral4

variable (m : ℕ)

noncomputable def cL (hm : 1 ≤ m) : DihedralAlg m →ₗ[ℚ] (ℤ → ℚ) :=
  (LinearMap.applyₗ (dl 0)) ∘ₗ (rho m hm).toLinearMap

theorem cL_apply (hm : 1 ≤ m) (v : DihedralAlg m) : cL m hm v = rho m hm v (dl 0) := rfl

theorem dl_li (s : Finset ℤ) : LinearIndependent ℚ (fun i : s => dl (i : ℤ)) := by
  rw [linearIndependent_iff']
  intro t g hg i hi
  have := congrFun hg (i : ℤ)
  simp only [Finset.sum_apply, Pi.smul_apply, dl, smul_eq_mul, Pi.zero_apply, mul_ite,
    mul_one, mul_zero] at this
  rw [Finset.sum_eq_single i] at this
  · simpa using this
  · intro j _ hj
    rw [if_neg]
    intro h; exact hj (Subtype.ext h.symm)
  · intro h; exact absurd hi h

theorem wd_li (hm : 1 ≤ m) : LinearIndependent ℚ (fun i : Sset m => wd m i) := by
  apply LinearIndependent.of_comp (cL m hm)
  have : (cL m hm) ∘ (fun i : Sset m => wd m i) = fun i : Sset m => dl (i : ℤ) := by
    funext i; exact c_wd m hm i i.2
  rw [this]
  exact dl_li _

noncomputable def bD (hm : 1 ≤ m) : Module.Basis (Sset m) ℚ (DihedralAlg m) :=
  Module.Basis.mk (wd_li m hm) (by rw [wd_span m hm])

theorem bD_apply (hm : 1 ≤ m) (i : Sset m) : bD m hm i = wd m i := by
  simp [bD]

theorem cL_coord (hm : 1 ≤ m) (v : DihedralAlg m) (n : ℤ) :
    cL m hm v n = if h : n ∈ Sset m then (bD m hm).repr v ⟨n, h⟩ else 0 := by
  conv_lhs => rw [← (bD m hm).sum_repr v]
  simp only [map_sum, map_smul, bD_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hc : ∀ i : Sset m, cL m hm (wd m i) = dl (i : ℤ) := fun i => c_wd m hm i i.2
  simp only [hc, dl, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro j _ hj; rw [if_neg]; intro h'; exact hj (Subtype.ext h'.symm)
    · simp
  · apply Finset.sum_eq_zero
    intro j _; rw [if_neg]; intro h'; exact h (h' ▸ j.2)

theorem path (hm : 1 ≤ m) : ∀ d h : ℕ, m - h ≤ d → h ≤ m → ∀ f : ℤ → ℚ,
    (∀ k, f k ≠ 0 → 1 - (m : ℤ) ≤ k ∧ k ≤ m) →
    (∀ k : ℤ, -(h : ℤ) < k → k < h → f k = 0) → (f h ≠ 0 ∨ f (-(h : ℤ)) ≠ 0) →
    ∃ u : DihedralAlg m, rho m hm u f m ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro h hd hh f hs _ hf
    have : h = m := by omega
    subst this
    refine ⟨1, ?_⟩
    simp only [map_one, Module.End.one_apply]
    rcases hf with hf | hf
    · exact hf
    · have := hs _ hf; omega
  | succ d ih =>
    intro h hd hh f hs hz hf
    rcases Nat.eq_or_lt_of_le hh with he | hlt
    · subst he
      refine ⟨1, ?_⟩
      simp only [map_one, Module.End.one_apply]
      rcases hf with hf | hf
      · exact hf
      · have := hs _ hf; omega
    by_cases hneg : f (-(h : ℤ)) ≠ 0
    · obtain ⟨u, hu⟩ := ih (h + 1) (by omega) (by omega) (Xop m f)
        (fun k hk => by
          rw [Xop_apply] at hk; split_ifs at hk with c; · omega
          exact absurd rfl hk)
        (fun k hk1 hk2 => by
          rw [Xop_apply]; split_ifs with c
          · exact hz _ (by push_cast at hk1 hk2; omega) (by push_cast at hk1 hk2; omega)
          · rfl)
        (Or.inl (by
          rw [Xop_apply, if_pos (by push_cast; omega)]
          have : (1 : ℤ) - ((h + 1 : ℕ) : ℤ) = -(h : ℤ) := by push_cast; ring
          rw [this]; exact hneg))
      refine ⟨u * xg m, ?_⟩
      rw [map_mul, rho_x, Module.End.mul_apply]; exact hu
    · have hpos : f h ≠ 0 := by
        rcases hf with hf | hf
        · exact hf
        · exact absurd hf hneg
      have h1 : 1 ≤ h := by
        by_contra h0
        have : h = 0 := by omega
        subst this; simp at hneg hpos; exact hpos hneg
      obtain ⟨u, hu⟩ := ih (h + 1) (by omega) (by omega) (Yop m f)
        (fun k hk => by
          rw [Yop_apply] at hk; split_ifs at hk with c c2
          · omega
          · omega
          · exact absurd rfl hk)
        (fun k hk1 hk2 => by
          rw [Yop_apply]; split_ifs with c c2
          · exact hz _ (by push_cast at hk1 hk2; omega) (by push_cast at hk1 hk2; omega)
          · push_cast at hk1 hk2; omega
          · rfl)
        (by
          rcases Nat.lt_or_ge (h + 1) m with hl | hl
          · right
            rw [Yop_apply, if_pos (by push_cast; omega)]
            have : -(-((h + 1 : ℕ) : ℤ)) - 1 = (h : ℤ) := by push_cast; ring
            rw [this]; exact hpos
          · left
            have hm' : (h + 1 : ℕ) = m := by omega
            rw [Yop_apply, if_neg (by push_cast; omega), if_pos (by rw [hm'])]
            have : (m : ℤ) - 1 = h := by rw [← hm']; push_cast; ring
            rw [this, neg_ne_zero]; exact hpos)
      refine ⟨u * yg m, ?_⟩
      rw [map_mul, rho_y, Module.End.mul_apply]; exact hu

theorem frob_dihedral (hm : 1 ≤ m) : IsFrobeniusAlg (DihedralAlg m) := by
  have : FiniteDimensional ℚ (DihedralAlg m) := Module.Finite.of_basis (bD m hm)
  refine frob_of_sep _ ((LinearMap.proj (m : ℤ)) ∘ₗ cL m hm) ?_
  intro v hv
  have hex : ∃ h : ℕ, ∃ k : ℤ, (k = h ∨ k = -(h : ℤ)) ∧ cL m hm v k ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hv
    apply (bD m hm).repr.injective
    ext i
    have := cL_coord m hm v i
    rw [dif_pos i.2] at this
    simp only [map_zero, Finsupp.zero_apply]
    rw [← this]
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (i : ℤ)
    · exact hno k _ (Or.inl hk)
    · exact hno k _ (Or.inr hk)
  classical
  let h := Nat.find hex
  obtain ⟨k, hk, hck⟩ := Nat.find_spec hex
  have hsup : ∀ k, cL m hm v k ≠ 0 → 1 - (m : ℤ) ≤ k ∧ k ≤ m := by
    intro k hk
    rw [cL_coord] at hk
    split_ifs at hk with hm'
    · simpa [Sset] using hm'
    · exact absurd rfl hk
  have hhm : Nat.find hex ≤ m := by
    have := hsup k hck
    rcases hk with hk | hk <;> omega
  obtain ⟨u, hu⟩ := path m hm (m - Nat.find hex) (Nat.find hex) le_rfl hhm (cL m hm v) hsup
    (fun k' hk1 hk2 => by
      by_contra hne
      have := Nat.find_min hex (m := k'.natAbs) (by omega)
      apply this
      refine ⟨k', ?_, hne⟩
      rcases Int.natAbs_eq k' with h' | h'
      · left; exact h'
      · right; exact h')
    (by rcases hk with hk | hk
        · left; rw [← hk]; exact hck
        · right; rw [← hk]; exact hck)
  refine ⟨u, ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
    Function.eval, cL_apply, map_mul, Module.End.mul_apply]
  exact hu

theorem card_Sset : Fintype.card (Sset m) = 2 * m := by
  rw [Fintype.card_coe (Sset m)]
  simp only [Sset, Int.card_Icc]
  omega

theorem part1 : ∀ m : ℕ, 1 ≤ m →
    Nonempty (Module.Basis (Fin (2 * m)) ℚ (DihedralAlg m)) ∧
    IsFrobeniusAlg (DihedralAlg m) := fun m hm =>
  ⟨⟨(bD m hm).reindex (Fintype.equivFinOfCardEq (card_Sset m))⟩, frob_dihedral m hm⟩

end dihedral4

end OMA.X148W5A

namespace OMA.X148W5A

open OMA.S_mo_469231

section v4

noncomputable def xv : RedundantV4Alg := RingQuot.mkAlgHom ℚ RedundantV4Rel (FreeAlgebra.ι ℚ 0)
noncomputable def yv : RedundantV4Alg := RingQuot.mkAlgHom ℚ RedundantV4Rel (FreeAlgebra.ι ℚ 1)

theorem xv_sq : xv * xv = 0 := by
  have := RingQuot.mkAlgHom_rel ℚ RedundantV4Rel.x_sq
  simpa [xv, map_pow, pow_two] using this

theorem yv_sq : yv * yv = 0 := by
  have := RingQuot.mkAlgHom_rel ℚ RedundantV4Rel.y_sq
  simpa [yv, map_pow, pow_two] using this

theorem xv_comm : xv * yv = yv * xv := by
  have := RingQuot.mkAlgHom_rel ℚ RedundantV4Rel.comm
  simpa [xv, yv] using this

theorem xyv : xv * yv = 0 := by
  have h := RingQuot.mkAlgHom_rel ℚ RedundantV4Rel.sum_sq
  simp only [map_pow, map_add, map_zero] at h
  change (xv + yv) ^ 2 = 0 at h
  rw [pow_two, add_mul, mul_add, mul_add, xv_sq, yv_sq, ← xv_comm, zero_add, add_zero] at h
  have h2 : (2 : ℚ) • (xv * yv) = 0 := by rw [two_smul]; exact h
  have h3 := congrArg (fun t => (1 / 2 : ℚ) • t) h2
  simp only [smul_smul, smul_zero] at h3
  norm_num at h3
  exact h3

theorem yxv : yv * xv = 0 := by rw [← xv_comm, xyv]

noncomputable def Xv : Module.End ℚ (ℤ → ℚ) where
  toFun f k := if k = 1 then f 0 else 0
  map_add' f g := by ext k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

noncomputable def Yv : Module.End ℚ (ℤ → ℚ) where
  toFun f k := if k = 2 then f 0 else 0
  map_add' f g := by ext k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem Xv_apply (f : ℤ → ℚ) (k : ℤ) : Xv f k = if k = 1 then f 0 else 0 := rfl
theorem Yv_apply (f : ℤ → ℚ) (k : ℤ) : Yv f k = if k = 2 then f 0 else 0 := rfl

noncomputable def rhoV : RedundantV4Alg →ₐ[ℚ] Module.End ℚ (ℤ → ℚ) :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ (fun i => if i = 0 then Xv else Yv), by
    intro a b h
    cases h with
    | x_sq =>
      simp only [map_pow, FreeAlgebra.lift_ι_apply, map_zero]
      ext f k; simp [pow_two, Xv_apply]
    | y_sq =>
      simp only [map_pow, FreeAlgebra.lift_ι_apply, map_zero]
      ext f k; simp [pow_two, Yv_apply]
    | sum_sq =>
      simp only [map_pow, map_add, FreeAlgebra.lift_ι_apply, map_zero]
      ext f k; simp only [pow_two, Module.End.mul_apply, LinearMap.add_apply, Pi.add_apply]
      simp [Xv_apply, Yv_apply]
    | comm =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      ext f k; simp [Xv_apply, Yv_apply]⟩

theorem rhoV_x : rhoV xv = Xv := by simp [rhoV, xv]
theorem rhoV_y : rhoV yv = Yv := by simp [rhoV, yv]

noncomputable def cV : RedundantV4Alg →ₗ[ℚ] (ℤ → ℚ) :=
  (LinearMap.applyₗ (dl 0)) ∘ₗ rhoV.toLinearMap

theorem cV_apply (v : RedundantV4Alg) : cV v = rhoV v (dl 0) := rfl

noncomputable def wv : Fin 3 → RedundantV4Alg := ![1, xv, yv]

theorem wv_span : Submodule.span ℚ (Set.range wv) = ⊤ := by
  apply span_top
  · exact Submodule.subset_span ⟨0, rfl⟩
  · intro i s hs
    induction hs using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      fin_cases i <;> fin_cases j
      · change xv * 1 ∈ _
        rw [mul_one]; exact Submodule.subset_span ⟨1, rfl⟩
      · change xv * xv ∈ _
        rw [xv_sq]; exact Submodule.zero_mem _
      · change xv * yv ∈ _
        rw [xyv]; exact Submodule.zero_mem _
      · change yv * 1 ∈ _
        rw [mul_one]; exact Submodule.subset_span ⟨2, rfl⟩
      · change yv * xv ∈ _
        rw [yxv]; exact Submodule.zero_mem _
      · change yv * yv ∈ _
        rw [yv_sq]; exact Submodule.zero_mem _
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

theorem cV_1 : cV 1 = dl 0 := by simp [cV_apply]
theorem cV_x : cV xv = dl 1 := by
  rw [cV_apply, rhoV_x]; ext k; simp [Xv_apply, dl]
theorem cV_y : cV yv = dl 2 := by
  rw [cV_apply, rhoV_y]; ext k; simp [Yv_apply, dl]

theorem decomp (u : RedundantV4Alg) :
    u = (cV u 0) • (1 : RedundantV4Alg) + (cV u 1) • xv + (cV u 2) • yv := by
  have hu : u ∈ Submodule.span ℚ (Set.range wv) := by rw [wv_span]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨g, rfl⟩ := hu
  simp only [Fin.sum_univ_three, wv, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_smul, cV_1, cV_x, cV_y,
    Pi.add_apply, Pi.smul_apply, dl, smul_eq_mul]
  norm_num

theorem wv_li : LinearIndependent ℚ wv := by
  apply LinearIndependent.of_comp cV
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp only [Fin.sum_univ_three, Function.comp_apply, wv, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    cV_1, cV_x, cV_y, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, dl, smul_eq_mul,
    Pi.zero_apply] at h0 h1 h2
  norm_num at h0 h1 h2
  fin_cases i <;> assumption

theorem mul_soc (u v : RedundantV4Alg) (a b : ℚ) (hv : v = a • xv + b • yv) :
    u * v = (cV u 0) • v ∧ v * u = (cV u 0) • v := by
  rw [decomp u]
  subst hv
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, xv_sq, yv_sq, xyv, yxv,
    smul_zero, add_zero, zero_add, smul_add, map_add, map_smul]
  simp only [cV_1, cV_x, cV_y, Pi.add_apply, Pi.smul_apply, dl, smul_eq_mul]
  norm_num
  constructor <;> simp only [smul_smul, mul_comm]

theorem v4_kill (lam : RedundantV4Alg →ₗ[ℚ] ℚ) :
    ∃ v : RedundantV4Alg, v ≠ 0 ∧ lam v = 0 ∧ ∃ a b : ℚ, v = a • xv + b • yv := by
  by_cases hx : lam xv = 0
  · refine ⟨xv, fun h => ?_, hx, 1, 0, by simp⟩
    have := congrArg cV h
    rw [cV_x, map_zero] at this
    have := congrFun this 1
    simp [dl] at this
  · refine ⟨(lam yv) • xv + (-lam xv) • yv, fun h => ?_, ?_, _, _, rfl⟩
    · have := congrFun (congrArg cV h) 2
      simp [cV_x, cV_y, dl] at this
      exact hx this
    · simp only [map_add, map_smul, smul_eq_mul]; ring

theorem part3 : Nonempty (Module.Basis (Fin 3) ℚ RedundantV4Alg) ∧
      ¬ IsFrobeniusAlg RedundantV4Alg ∧
      ∀ lam : RedundantV4Alg →ₗ[ℚ] ℚ, ∃ v : RedundantV4Alg, v ≠ 0 ∧
        ∀ u : RedundantV4Alg, lam (u * v) = 0 := by
  refine ⟨⟨Module.Basis.mk wv_li (by rw [wv_span])⟩, ?_, ?_⟩
  · rintro ⟨lam, Phi, hPhi⟩
    obtain ⟨v, hv, hl, a, b, hab⟩ := v4_kill lam
    apply hv
    apply Phi.injective
    rw [map_zero]
    ext u
    rw [hPhi, (mul_soc u v a b hab).2, map_smul, hl, smul_zero]
    rfl
  · intro lam
    obtain ⟨v, hv, hl, a, b, hab⟩ := v4_kill lam
    exact ⟨v, hv, fun u => by rw [(mul_soc u v a b hab).1, map_smul, hl, smul_zero]⟩

end v4

end OMA.X148W5A

namespace OMA.X148W5A

open OMA.S_mo_469231 MvPolynomial

section abelian

variable {k : ℕ} (n : Fin k → ℕ)

noncomputable abbrev Iab : Ideal (MvPolynomial (Fin k) ℚ) :=
  Ideal.span (Set.range fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) ℚ) ^ (n i))

theorem memI (p : MvPolynomial (Fin k) ℚ) :
    p ∈ Iab n ↔ ∀ d ∈ p.support, ∃ i, n i ≤ d i := by
  have hs : (Set.range fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) ℚ) ^ (n i)) =
      (fun s => monomial s (1 : ℚ)) '' (Set.range fun i : Fin k => Finsupp.single i (n i)) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    simp [X_pow_eq_monomial]
  rw [Iab, hs, mem_ideal_span_monomial_image]
  apply forall_congr'; intro d; apply forall_congr'; intro _
  constructor
  · rintro ⟨s, ⟨i, rfl⟩, hle⟩
    exact ⟨i, by simpa using hle i⟩
  · rintro ⟨i, hi⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [Finsupp.single_le_iff]; exact hi

abbrev Eab := ∀ i : Fin k, Fin (n i)

noncomputable def toF (e : Eab n) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))

theorem toF_apply (e : Eab n) (i : Fin k) : toF n e i = e i := rfl

theorem toF_inj : Function.Injective (toF n) := by
  intro a b h
  funext i
  have := DFunLike.congr_fun h i
  simp only [toF_apply] at this
  exact Fin.ext this

noncomputable def mkq : MvPolynomial (Fin k) ℚ →ₐ[ℚ] AbelianAlg n := Ideal.Quotient.mkₐ ℚ (Iab n)

theorem mkq_big (d : Fin k →₀ ℕ) (a : ℚ) (h : ∃ i, n i ≤ d i) : mkq n (monomial d a) = 0 := by
  rw [mkq, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, memI]
  intro d' hd'
  have := support_monomial_subset hd'
  simp only [Finset.mem_singleton] at this
  subst this; exact h

noncomputable def Psi : (Eab n →₀ ℚ) →ₗ[ℚ] AbelianAlg n :=
  Finsupp.linearCombination ℚ (fun e => mkq n (monomial (toF n e) 1))

theorem Psi_inj : Function.Injective (Psi n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  rw [Psi, Finsupp.linearCombination_apply, Finsupp.sum] at hc
  have hp : (∑ e ∈ c.support, monomial (toF n e) (c e)) ∈ Iab n := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℚ]
    rw [map_sum]
    rw [← hc]
    apply Finset.sum_congr rfl
    intro e _
    rw [← map_smul]
    rw [smul_monomial, smul_eq_mul, mul_one]
    rfl
  rw [memI] at hp
  ext e
  by_contra hne
  have hcoef : coeff (toF n e) (∑ e ∈ c.support, monomial (toF n e) (c e)) = c e := by
    rw [coeff_sum]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb; rw [coeff_monomial, if_neg]; intro h; exact hb (toF_inj n h)
    · intro h; exact absurd (Finsupp.mem_support_iff.mpr hne) h
  have hmem : toF n e ∈ (∑ e ∈ c.support, monomial (toF n e) (c e)).support := by
    rw [mem_support_iff, hcoef]; exact hne
  obtain ⟨i, hi⟩ := hp _ hmem
  rw [toF_apply] at hi
  exact absurd (e i).2 (by omega)

theorem small_eq (d : Fin k →₀ ℕ) (h : ¬ ∃ i, n i ≤ d i) :
    ∃ e : Eab n, toF n e = d := by
  push Not at h
  refine ⟨fun i => ⟨d i, h i⟩, ?_⟩
  ext i; rfl

theorem Psi_surj : Function.Surjective (Psi n) := by
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ (Iab n) q
  change ∃ c, Psi n c = mkq n p
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    by_cases h : ∃ i, n i ≤ d i
    · exact ⟨0, by rw [map_zero, mkq_big n d a h]⟩
    · obtain ⟨e, rfl⟩ := small_eq n d h
      refine ⟨Finsupp.single e a, ?_⟩
      rw [Psi, Finsupp.linearCombination_single, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  | add p q hp hq =>
    obtain ⟨c1, h1⟩ := hp
    obtain ⟨c2, h2⟩ := hq
    exact ⟨c1 + c2, by rw [map_add, h1, h2, map_add]⟩

noncomputable def bA : Module.Basis (Eab n) ℚ (AbelianAlg n) :=
  (Finsupp.basisSingleOne).map (LinearEquiv.ofBijective (Psi n) ⟨Psi_inj n, Psi_surj n⟩)

theorem bA_apply (e : Eab n) : bA n e = mkq n (monomial (toF n e) 1) := by
  simp [bA, Psi]

def topE (hn : ∀ i, 1 ≤ n i) : Eab n := fun i => ⟨n i - 1, by have := hn i; omega⟩

theorem lam_mono (hn : ∀ i, 1 ≤ n i) (d : Fin k →₀ ℕ) :
    (bA n).coord (topE n hn) (mkq n (monomial d 1)) = if d = toF n (topE n hn) then 1 else 0 := by
  by_cases h : ∃ i, n i ≤ d i
  · rw [mkq_big n d 1 h, map_zero, if_neg]
    rintro rfl
    obtain ⟨i, hi⟩ := h
    rw [toF_apply] at hi
    simp [topE] at hi
    have := hn i; omega
  · obtain ⟨e, rfl⟩ := small_eq n d h
    rw [← bA_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases he : e = topE n hn
    · subst he; simp
    · rw [if_neg (fun h' => he (toF_inj n h')), Finsupp.single_apply, if_neg he]

theorem frob_ab (hn : ∀ i, 1 ≤ n i) : IsFrobeniusAlg (AbelianAlg n) := by
  have : FiniteDimensional ℚ (AbelianAlg n) := Module.Finite.of_basis (bA n)
  refine frob_of_sep _ ((bA n).coord (topE n hn)) ?_
  intro v hv
  obtain ⟨d0, hd0⟩ : ∃ d0, (bA n).repr v d0 ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hv
    apply (bA n).repr.injective
    ext d; simp [hno d]
  refine ⟨mkq n (monomial (toF n (topE n hn) - toF n d0) 1), ?_⟩
  conv_lhs => rw [← (bA n).sum_repr v]
  rw [Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single d0]
  · rw [mul_smul_comm, map_smul, bA_apply, ← map_mul, monomial_mul, one_mul, lam_mono, if_pos]
    · simpa using hd0
    · ext i
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, toF_apply]
      have := (d0 i).2
      simp only [topE]
      omega
  · intro e _ he
    rw [mul_smul_comm, map_smul, bA_apply, ← map_mul, monomial_mul, one_mul, lam_mono, if_neg,
      smul_zero]
    intro h
    apply he
    funext i
    have := DFunLike.congr_fun h i
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, toF_apply] at this
    have h1 := (d0 i).2
    have h2 := (e i).2
    simp only [topE] at this
    exact Fin.ext (by omega)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem part2 : ∀ (k : ℕ) (n : Fin k → ℕ), (∀ i, 1 ≤ n i) →
      Nonempty (Module.Basis (∀ i : Fin k, Fin (n i)) ℚ (AbelianAlg n)) ∧
      IsFrobeniusAlg (AbelianAlg n) := fun _ n hn => ⟨⟨bA n⟩, frob_ab n hn⟩

end abelian

end OMA.X148W5A

theorem OMA.solution : type_of% @OMA.S_mo_469231.main :=
  ⟨OMA.X148W5A.part1, OMA.X148W5A.part2, OMA.X148W5A.part3⟩
