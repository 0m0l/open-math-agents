import OMAStatements.S_mo_232846
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_232846

instance zInst (K : CupIAlg) : Zero K.Carrier := ⟨K.zero⟩
instance aInst (K : CupIAlg) : Add K.Carrier := ⟨K.add⟩
instance nInst (K : CupIAlg) : Neg K.Carrier := ⟨fun a => a⟩

instance acgInst (K : CupIAlg) : AddCommGroup K.Carrier where
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := fun a => by
    show K.add a K.zero = a
    rw [K.add_comm]; exact K.zero_add a
  add_comm := K.add_comm
  neg_add_cancel := K.add_self
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem addE (K : CupIAlg) (a b : K.Carrier) : K.add a b = a + b := rfl
theorem zeroE (K : CupIAlg) : K.zero = (0 : K.Carrier) := rfl

theorem two_eq (K : CupIAlg) (a : K.Carrier) : a + a = 0 := K.add_self a

theorem smul_red (K : CupIAlg) (n : ℤ) (x : K.Carrier) : n • x = (n % 2) • x := by
  conv_lhs => rw [← Int.mul_ediv_add_emod n 2]
  rw [add_zsmul, mul_comm, mul_zsmul, two_zsmul, two_eq, smul_zero, zero_add]

theorem dAdd (K : CupIAlg) (a b : K.Carrier) : K.d (a + b) = K.d a + K.d b := K.d_add a b
theorem cupAddL (K : CupIAlg) (i : ℕ) (a₁ a₂ b : K.Carrier) :
    K.cup i (a₁ + a₂) b = K.cup i a₁ b + K.cup i a₂ b := K.cup_add_left i a₁ a₂ b
theorem cupAddR (K : CupIAlg) (i : ℕ) (a b₁ b₂ : K.Carrier) :
    K.cup i a (b₁ + b₂) = K.cup i a b₁ + K.cup i a b₂ := K.cup_add_right i a b₁ b₂
theorem dCup0 (K : CupIAlg) (a b : K.Carrier) :
    K.d (K.cup 0 a b) = K.cup 0 (K.d a) b + K.cup 0 a (K.d b) := K.d_cup_zero a b
theorem dCupS (K : CupIAlg) (i : ℕ) (a b : K.Carrier) :
    K.d (K.cup (i + 1) a b) =
      K.cup (i + 1) (K.d a) b + K.cup (i + 1) a (K.d b) + (K.cup i a b + K.cup i b a) :=
  K.d_cup_succ i a b

theorem dZero (K : CupIAlg) : K.d 0 = 0 := by
  have h := dAdd K 0 0
  rw [add_zero] at h
  have h2 : K.d 0 + K.d 0 = 0 := two_eq K _
  rw [← h] at h2; exact h2

theorem cupZeroL (K : CupIAlg) (i : ℕ) (b : K.Carrier) : K.cup i 0 b = 0 := by
  have h := cupAddL K i 0 0 b
  rw [add_zero] at h
  have h2 := two_eq K (K.cup i 0 b)
  rw [← h] at h2; exact h2

theorem cupZeroR (K : CupIAlg) (i : ℕ) (a : K.Carrier) : K.cup i a 0 = 0 := by
  have h := cupAddR K i a 0 0
  rw [add_zero] at h
  have h2 := two_eq K (K.cup i a 0)
  rw [← h] at h2; exact h2

theorem dSq (K : CupIAlg) (i : ℕ) (u : K.Carrier) :
    K.d (K.cup i u u) = K.cup i (K.d u) u + K.cup i u (K.d u) := by
  cases i with
  | zero => exact dCup0 K u u
  | succ j => rw [dCupS, two_eq, add_zero]

theorem cocyc (K : CupIAlg) (i : ℕ) (x : K.Carrier) (hx : IsCocycle K x) :
    IsCocycle K (K.cup i x x) := by
  unfold IsCocycle at *
  rw [zeroE] at hx ⊢
  rw [dSq, hx, cupZeroL, cupZeroR, add_zero]

theorem cohom (K : CupIAlg) (i : ℕ) (x y : K.Carrier) (hx : IsCocycle K x)
    (hxy : Cohomologous K x y) : Cohomologous K (K.cup i x x) (K.cup i y y) := by
  unfold IsCocycle at hx
  obtain ⟨u, hu⟩ := hxy
  rw [addE] at hu
  rw [zeroE] at hx
  have hy : y = x + K.d u := by
    rw [hu, ← add_assoc, two_eq, zero_add]
  subst hy
  unfold Cohomologous IsCoboundary
  rw [addE]
  cases i with
  | zero =>
    refine ⟨K.cup 0 x u + K.cup 0 u x + K.cup 0 u (K.d u), ?_⟩
    rw [dAdd, dAdd, dCup0, dCup0, dCup0, hx, K.d_d, zeroE, cupZeroL, cupZeroR,
      cupAddL, cupAddR, cupAddR]
    rw [← sub_eq_zero]
    abel_nf
    simp only [smul_red K 2, smul_red K 3, smul_red K 4, smul_red K (-1), smul_red K (-2),
      smul_red K (-3), smul_red K (-4)]
    norm_num
  | succ j =>
    refine ⟨K.cup (j + 1) x u + K.cup (j + 1) u x + K.cup (j + 1) u (K.d u) + K.cup j u u, ?_⟩
    rw [dAdd, dAdd, dAdd, dCupS, dCupS, dCupS, dSq, hx, K.d_d, zeroE, cupZeroL, cupZeroR,
      cupAddL, cupAddR, cupAddR]
    rw [← sub_eq_zero]
    abel_nf
    simp only [smul_red K 2, smul_red K 3, smul_red K 4, smul_red K (-1), smul_red K (-2),
      smul_red K (-3), smul_red K (-4)]
    norm_num

theorem part1 : Part1SteenrodOpsWellDefined := by
  intro K i
  exact ⟨fun x hx => cocyc K i x hx, fun x y hx _ hxy => cohom K i x y hx hxy⟩

theorem cobAdd (K : CupIAlg) (a b : K.Carrier) (ha : IsCoboundary K a)
    (hb : IsCoboundary K b) : IsCoboundary K (a + b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u + v, dAdd K u v⟩

theorem fZero {K L : CupIAlg} (f : CupIMap K L) : f.fn 0 = 0 := by
  have h := f.map_add 0 0
  rw [addE, addE, add_zero] at h
  have h2 := two_eq L (f.fn 0)
  rw [← h] at h2; exact h2

theorem qi_iff {K L : CupIAlg} (f : CupIMap K L) (hf : IsQuasiIso f) :
    HasVanishingHigherOps K ↔ HasVanishingHigherOps L := by
  constructor
  · intro hK i y hy
    obtain ⟨x, hx, hxy⟩ := hf.2 y hy
    have hfx : IsCocycle L (f.fn x) := by
      unfold IsCocycle at *
      rw [← f.map_d, hx, zeroE, fZero, zeroE]
    have h1 := cohom L (i + 1) (f.fn x) y hfx hxy
    obtain ⟨w, hw⟩ := hK i x hx
    have h2 : IsCoboundary L (L.cup (i + 1) (f.fn x) (f.fn x)) :=
      ⟨f.fn w, by rw [← f.map_d, hw, f.map_cup]⟩
    unfold Cohomologous at h1
    rw [addE] at h1
    have h3 := cobAdd L _ _ h2 h1
    rw [← add_assoc, two_eq, zero_add] at h3
    exact h3
  · intro hL i x hx
    have hfx : IsCocycle L (f.fn x) := by
      unfold IsCocycle at *
      rw [← f.map_d, hx, zeroE, fZero, zeroE]
    apply hf.1 _ (cocyc K (i + 1) x hx)
    rw [f.map_cup]
    exact hL i _ hfx

theorem zig_iff : ∀ K L : CupIAlg, ZigzagQuasiIso K L →
    (HasVanishingHigherOps K ↔ HasVanishingHigherOps L) := by
  intro K L h
  induction h with
  | refl K => exact Iff.rfl
  | fwd f hf _ ih => exact (qi_iff f hf).trans ih
  | bwd f hf _ ih => exact (qi_iff f hf).symm.trans ih

theorem strict_van (A : CupIAlg) (h : StrictBinaryData A) : HasVanishingHigherOps A := by
  intro i x _
  exact ⟨0, by rw [dZero, h.2, zeroE]⟩

theorem part2 : Part2NecessaryCriterion :=
  ⟨strict_van, zig_iff, fun K A hA hz => (zig_iff K A hz).2 (strict_van A hA)⟩

theorem part3 : IntegralWitness := by
  refine ⟨fun _ _ a b => a * b, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i a; simp
  · intro i a; simp
  · intro i j a b; simp [mul_comm]
  · intro i j k a b c; simp [mul_assoc]
  · intro i j a b c; simp [add_mul]
  · intro i j a b c; simp [mul_add]
  · intro i k a b hab
    unfold square
    split_ifs with hk
    · rcases h : 2 * i - k with _ | n
      · simp only [reducedCup]
        unfold SameClass at hab
        rw [Int.mul_emod, hab, ← Int.mul_emod]
      · simp [reducedCup]
    · rfl
  · intro i k a hk
    unfold square
    rw [if_pos hk.le]
    obtain ⟨n, hn⟩ : ∃ n, 2 * i - k = n + 1 := ⟨2 * i - k - 1, by omega⟩
    rw [hn]; rfl
  · intro i _
    refine ⟨1, by unfold SameClass; decide, ?_⟩
    unfold square SameClass
    rw [if_pos le_rfl, Nat.sub_self]
    simp [reducedCup]

end OMA.S_mo_232846

theorem OMA.solution : type_of% @OMA.S_mo_232846.main :=
  ⟨OMA.S_mo_232846.part1, OMA.S_mo_232846.part2, OMA.S_mo_232846.part3⟩
