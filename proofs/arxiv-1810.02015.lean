import OMAStatements.S_arxiv_1810_02015
import Mathlib

open OMA.S_arxiv_1810_02015

namespace OMA.D1810

/-- The root pairing with no roots on the zero lattice. -/
def P0 : RootPairing Empty ℤ Unit Unit where
  toLinearMap := 0
  isPerfPair_toLinearMap :=
    ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨(), Subsingleton.elim _ _⟩⟩,
     ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨(), Subsingleton.elim _ _⟩⟩⟩
  root := ⟨Empty.elim, fun a => a.elim⟩
  coroot := ⟨Empty.elim, fun a => a.elim⟩
  root_coroot_two := fun i => i.elim
  reflectionPerm := fun i => i.elim
  reflectionPerm_root := fun i => i.elim
  reflectionPerm_coroot := fun i => i.elim

instance : P0.IsReduced := ⟨fun i => i.elim⟩

/-- The empty base. -/
def b0 : P0.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := fun i => i.elim
  coroot_mem_or_neg_mem := fun i => i.elim

instance : Subsingleton P0.weylGroup := by
  constructor
  rintro ⟨g, hg⟩ ⟨g', hg'⟩
  have h1 : P0.weylGroup = ⊥ := by
    rw [RootPairing.weylGroup, Set.range_eq_empty, Subgroup.closure_empty]
  rw [h1, Subgroup.mem_bot] at hg hg'
  subst hg hg'
  rfl

noncomputable instance : Unique (ExtendedWeyl P0) where
  default := WeylOne P0
  uniq := fun _ => Subsingleton.elim _ _

theorem one_coeff (n : ℤ) : (1 : Coeff).coeff n = if n = 0 then 1 else 0 := by
  rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
  simp only [eq_comm]

theorem length0 (x : ExtendedWeyl P0) : Length P0 b0 x = 0 := by
  simp [Length]

/-- The Hecke datum on the one-element extended Weyl group. -/
noncomputable def D0 : HeckeDatum P0 b0 Coeff where
  T := Module.Basis.singleton _ Coeff
  Tunit := fun _ => 1
  Tunit_eq := fun x => by simp
  T_identity := by simp
  T_mul := fun x y _ => by simp
  T_quadratic := fun s hs => by
    exfalso
    have := hs.1
    rw [length0] at this
    exact absurd this (by norm_num)
  kl := fun x => Finsupp.single x 1
  kl_diagonal := fun x => by simp
  kl_lower := fun x y hxy _ => absurd (Subsingleton.elim y x) hxy
  kl_bar := fun x => by
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [length0]
  C := Module.Basis.singleton _ Coeff
  C_eq := fun x => by
    rw [Finsupp.sum_single_index (by simp)]
    simp [length0, signed, sign]
  a := fun _ => 0
  a_def := fun z => by
    refine ⟨fun x y n hn => ?_, fun a _ => Nat.zero_le a⟩
    simp only [Module.Basis.singleton_apply, mul_one, Module.Basis.singleton_repr]
    have : n ≠ 0 := by omega
    rw [one_coeff, if_neg this]

end OMA.D1810

open OMA.D1810 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1810_02015.main) := by
  intro h
  obtain ⟨c, t, -, hsum, -, hc, -⟩ :=
    h P0 b0 D0 (Fintype.ofSubsingleton 1) (WeylOne P0)
  have h1 := hsum (WeylOne P0) 0
  simp only [and_self, if_true] at h1
  rw [finsum_eq_single _ (WeylOne P0) (fun x hx => absurd (Subsingleton.elim x _) hx)] at h1
  have hphi : phiCoordinate D0 (WeylOne P0) (WeylOne P0) = 0 ∨
      phiCoordinate D0 (WeylOne P0) (WeylOne P0) = 1 := by
    unfold phiCoordinate
    rw [finsum_eq_single _ (WeylOne P0) (fun x hx => absurd (Subsingleton.elim x _) hx)]
    split_ifs
    · right
      simp [D0]
    · left
      rfl
  rcases hphi with h0 | h0
  · rw [h0] at h1
    have : toSeries (0 : Coeff) = 0 := by
      ext n
      simp [toSeries]
    rw [this, mul_zero] at h1
    simp at h1
  · rw [h0] at h1
    have : toSeries (1 : Coeff) = 1 := by
      ext n
      simp only [toSeries, HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_one]
      rw [one_coeff]
      by_cases hn : n = 0 <;> simp [hn]
    rw [this, mul_one] at h1
    have := (hc (WeylOne P0)).2 0
    omega
