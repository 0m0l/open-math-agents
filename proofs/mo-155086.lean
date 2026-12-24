import OMAStatements.S_mo_155086
import Mathlib

open OMA.S_mo_155086
open scoped BigOperators Matrix

namespace OMA.P_mo_155086

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def leftMap (B : V → V → ℝ) (b : IsBilinear B) (y : V) : V →ₗ[ℝ] ℝ :=
  ⟨⟨fun x => B x y, fun _ _ => b.1 _ _ _⟩, fun _ _ => b.2.1 _ _ _⟩

def rightMap (B : V → V → ℝ) (b : IsBilinear B) (x : V) : V →ₗ[ℝ] ℝ :=
  ⟨⟨fun y => B x y, fun _ _ => b.2.2.1 _ _ _⟩, fun _ _ => b.2.2.2 _ _ _⟩

theorem skew {f : V → V → W}
    (ha : ∀ x y z, f (x + y) z = f x z + f y z)
    (hb : ∀ x y z, f x (y + z) = f x y + f x z)
    (hd : ∀ x, f x x = 0) (x y : V) : f x y = -f y x := by
  have h := hd (x + y)
  rw [ha, hb, hb, hd, hd, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem split (Z S : Type) [AddCommGroup Z] [Module ℝ Z] [AddCommGroup S] [Module ℝ S]
    (br : S → S → S) (h : IsLieBracket br) (hp : IsPerfectLie br)
    (B : (Z × S) → (Z × S) → ℝ)
    (b : IsCE2Cocycle (fun x y : Z × S => ((0 : Z), br x.2 y.2)) B) :
    (∀ z s, B (z, 0) (0, s) = 0 ∧ B (0, s) (z, 0) = 0) ∧
    (∀ z t s r, B (z, s) (t, r) = B (z, 0) (t, 0) + B (0, s) (0, r)) ∧
    (∀ z s, (z, s) ∈ sympKernel B ↔
      z ∈ sympKernel (fun a c => B (a, 0) (c, 0)) ∧
      s ∈ sympKernel (fun a c => B (0, a) (0, c))) := by
  have lz : ∀ y, B 0 y = 0 := fun y => (leftMap B b.1 y).map_zero
  have rz : ∀ x, B x 0 = 0 := fun x => (rightMap B b.1 x).map_zero
  have bz (x y : S) : br 0 y = 0 ∧ br x 0 = 0 := by
    simpa only [zero_smul] using And.intro (h.2.1 0 x y) (h.2.2.2.1 0 x y)
  have cross (z : Z) (s : S) : B (z, 0) (0, s) = 0 ∧ B (0, s) (z, 0) = 0 := by
    obtain ⟨n, x, y, rfl⟩ := hp s
    let L : S →ₗ[ℝ] ℝ := (leftMap B b.1 (z, 0)).comp (LinearMap.inr ℝ Z S)
    have hc (i : Fin n) : L (br (x i) (y i)) = 0 := by
      have hh := b.2.2 (0, x i) (0, y i) (z, 0)
      change B (0, br (x i) (y i)) (z, 0) + B (0, br (y i) 0) (0, x i) +
        B (0, br 0 (x i)) (0, y i) = 0 at hh
      change B (0, br (x i) (y i)) (z, 0) = 0
      rwa [(bz (y i) (x i)).1, (bz (y i) (x i)).2,
        show B (0, 0) (0, x i) = 0 from lz _, show B (0, 0) (0, y i) = 0 from lz _,
        add_zero, add_zero] at hh
    have hs : B (0, ∑ i, br (x i) (y i)) (z, 0) = 0 := by
      change L (∑ i, br (x i) (y i)) = 0
      simp [map_sum, hc]
    exact ⟨by rw [skew b.1.1 b.1.2.2.1 b.2.1 (z, 0), hs, neg_zero], hs⟩
  have dec (z t : Z) (s r : S) :
      B (z, s) (t, r) = B (z, 0) (t, 0) + B (0, s) (0, r) := by
    rw [show (z, s) = (z, 0) + (0, s) by simp,
      show (t, r) = (t, 0) + (0, r) by simp]
    simp only [b.1.1, b.1.2.2.1, (cross z r).1, (cross t s).2, add_zero, zero_add]
  refine ⟨cross, dec, fun z s => ⟨fun hb => ⟨?_, ?_⟩, ?_⟩⟩
  · intro t
    have hh : B (z, s) (t, 0) = 0 := hb (t, 0)
    rwa [dec, show B (0, s) (0, 0) = 0 from rz _, add_zero] at hh
  · intro r
    have hh : B (z, s) (0, r) = 0 := hb (0, r)
    rwa [dec, show B (z, 0) (0, 0) = 0 from rz _, zero_add] at hh
  · rintro ⟨hz, hs⟩ ⟨t, r⟩
    rw [dec, show B (z, 0) (t, 0) = 0 from hz t,
      show B (0, s) (0, r) = 0 from hs r, add_zero]

theorem kks (br : V → V → V) (g : V → V → ℝ)
    (h : IsLieBracket br) (b : IsAdInvariantInner br g) :
    (∀ w, IsCE2Cocycle br (kksForm br g w)) ∧
    (∀ w x, x ∈ sympKernel (kksForm br g w) ↔ br w x = 0) ∧
    (∀ w a x y, br w a = 0 →
      kksForm br g w (br a x) y + kksForm br g w x (br a y) = 0) ∧
    ((∃ s : V, s ≠ 0) → ∀ w, ∃ x, x ≠ 0 ∧ x ∈ sympKernel (kksForm br g w)) := by
  have bz (x y : V) : br 0 y = 0 ∧ br x 0 = 0 := by
    simpa only [zero_smul] using And.intro (h.2.1 0 x y) (h.2.2.2.1 0 x y)
  have sk := skew h.1 h.2.2.1 h.2.2.2.2.1
  have alt (w : V) : IsCE2Cocycle br (kksForm br g w) := by
    have gz : g w 0 = 0 := (rightMap g b.1 w).map_zero
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros
    all_goals try simp only [kksForm, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      b.1.2.2.1, b.1.2.2.2, h.2.2.2.2.1, gz]
    rename_i x y z
    have hj : br (br x y) z + br (br y z) x + br (br z x) y = 0 := by
      rw [sk (br x y) z, sk (br y z) x, sk (br z x) y, ← neg_add, ← neg_add]
      simpa only [add_comm, add_left_comm, add_assoc, neg_zero] using
        congrArg Neg.neg (h.2.2.2.2.2 x y z)
    simpa only [b.1.2.2.1, gz] using congrArg (g w) hj
  have ker (w x : V) : x ∈ sympKernel (kksForm br g w) ↔ br w x = 0 := by
    change (∀ y, g w (br x y) = 0) ↔ _
    simp_rw [← b.2.2.2]
    exact ⟨b.2.2.1 _, fun hz y => by rw [hz]; exact (leftMap g b.1 y).map_zero⟩
  refine ⟨alt, ker, ?_, ?_⟩
  · intro w a x y ha
    let B := kksForm br g w
    have hb := alt w
    have sb (u v : V) : B u v = -B v u := skew hb.1.1 hb.1.2.2.1 hb.2.1 u v
    have hz : ∀ y, B a y = 0 := (ker w a).2 ha
    have hn (u v : V) : B (-u) v = -B u v := (leftMap B hb.1 v).map_neg u
    have hc : B (br a x) y + B (br x y) a + B (br y a) x = 0 := hb.2.2 a x y
    rw [sb (br x y) a, hz, neg_zero, add_zero, sk y a, hn, sb (br a y) x, neg_neg] at hc
    exact hc
  · rintro ⟨s, hs⟩ w
    by_cases hw : w = 0
    · exact ⟨s, hs, (ker w s).2 (hw ▸ (bz s s).1)⟩
    · exact ⟨w, hw, (ker w w).2 (h.2.2.2.2.1 w)⟩

abbrev E := ℝ × ℝ × ℝ
def e₁ : E := (1, 0, 0)
def e₂ : E := (0, 1, 0)
def e₃ : E := (0, 0, 1)

theorem coord (x : E) : x.1 • e₁ + x.2.1 • e₂ + x.2.2 • e₃ = x := by
  rcases x with ⟨a,b,c⟩
  simp [e₁, e₂, e₃, Prod.ext_iff, smul_eq_mul]

theorem soLie : IsLieBracket so3Bracket := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp [so3Bracket, Prod.ext_iff, smul_eq_mul] <;> ring_nf <;> simp

theorem soPerfect : IsPerfectLie so3Bracket := by
  intro x
  refine ⟨3, ![x.1 • e₂, x.2.1 • e₃, x.2.2 • e₁], ![e₃, e₁, e₂], ?_⟩
  rw [Fin.sum_univ_three]
  simp [so3Bracket, e₁, e₂, e₃, smul_eq_mul]

theorem soInner : IsAdInvariantInner so3Bracket so3Dot := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals try (intros; simp [so3Dot, so3Bracket, smul_eq_mul]; ring)
  intro x hx
  have h₁ := hx e₁
  have h₂ := hx e₂
  have h₃ := hx e₃
  simp [so3Dot, e₁, e₂, e₃] at h₁ h₂ h₃
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem whitehead (B : E → E → ℝ) : IsCE2Cocycle so3Bracket B ↔
    ∃! w : E, ∀ x y, B x y = kksForm so3Bracket so3Dot w x y := by
  constructor
  · intro h
    let w := (B e₂ e₃, B e₃ e₁, B e₁ e₂)
    have sk := skew h.1.1 h.1.2.2.1 h.2.1
    have hw (x y : E) : B x y = kksForm so3Bracket so3Dot w x y := by
      conv_lhs => rw [← coord x, ← coord y]
      simp only [h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.1,
        sk e₁ e₃, sk e₂ e₁, sk e₃ e₂, kksForm, so3Bracket, so3Dot, w]
      ring
    refine ⟨w, hw, fun v hv => Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simpa [kksForm, so3Dot, so3Bracket, w, e₂, e₃] using (hv e₂ e₃).symm
    · simpa [kksForm, so3Dot, so3Bracket, w, e₁, e₃] using (hv e₃ e₁).symm
    · simpa [kksForm, so3Dot, so3Bracket, w, e₁, e₂] using (hv e₁ e₂).symm
  · rintro ⟨w, hw, _⟩
    rw [show B = kksForm so3Bracket so3Dot w from funext fun x => funext (hw x)]
    exact (kks so3Bracket so3Dot soLie soInner).1 w

theorem crossKernel (w x : E) (hw : w ≠ 0) :
    x ∈ sympKernel (kksForm so3Bracket so3Dot w) ↔ ∃ c : ℝ, x = c • w := by
  rw [(kks so3Bracket so3Dot soLie soInner).2.1]
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun a : E => a.2.1) h
    have h₃ := congrArg (fun a : E => a.2.2) h
    simp only [so3Bracket, Prod.fst_zero, Prod.snd_zero] at h₁ h₂ h₃
    by_cases ha : w.1 = 0
    · by_cases hb : w.2.1 = 0
      · have hc : w.2.2 ≠ 0 := fun hc => hw (Prod.ext ha (Prod.ext hb hc))
        refine ⟨x.2.2 / w.2.2, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
        all_goals simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        all_goals rw [div_mul_eq_mul_div₀]
        all_goals apply (eq_div_iff_mul_eq hc).2 <;> nlinarith
      · refine ⟨x.2.1 / w.2.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
        all_goals simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        all_goals rw [div_mul_eq_mul_div₀]
        all_goals apply (eq_div_iff_mul_eq hb).2 <;> nlinarith
    · refine ⟨x.1 / w.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      all_goals simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      all_goals rw [div_mul_eq_mul_div₀]
      all_goals apply (eq_div_iff_mul_eq ha).2 <;> nlinarith
  · rintro ⟨c, rfl⟩
    rw [soLie.2.2.2.1, soLie.2.2.2.2.1, smul_zero]

theorem evenT (k : ℕ) :
    IsCE2Cocycle (fun _ _ : Fin (2 * k) → ℝ => 0) (torusStdForm k) ∧
    ∀ u, u ∈ sympKernel (torusStdForm k) → u = 0 := by
  constructor
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros
    all_goals simp only [torusStdForm, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      zero_mul, sub_self, Finset.sum_const_zero, add_zero]
    all_goals first
      | rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
      | rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      | apply Finset.sum_eq_zero
    all_goals intros; ring
  intro u hu
  let v (j : Fin (2 * k)) : ℝ :=
    if h : j.val % 2 = 0 then -u ⟨j.val + 1, by omega⟩ else u ⟨j.val - 1, by omega⟩
  have hv (i : Fin k) :
      v ⟨2 * i.val, by omega⟩ = -u ⟨2 * i.val + 1, by omega⟩ ∧
      v ⟨2 * i.val + 1, by omega⟩ = u ⟨2 * i.val, by omega⟩ := by
    constructor <;> simp only [v, dif_pos (show (2 * i.val) % 2 = 0 by omega),
      dif_neg (show ¬ (2 * i.val + 1) % 2 = 0 by omega), Nat.add_sub_cancel]
  have hs := hu v
  unfold torusStdForm at hs
  simp_rw [(hv _).1, (hv _).2, mul_neg, sub_neg_eq_add] at hs
  funext j
  let i : Fin k := ⟨j.val / 2, by omega⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).mp hs i (Finset.mem_univ i)
  change u ⟨2 * i.val, _⟩ * u ⟨2 * i.val, _⟩ +
    u ⟨2 * i.val + 1, _⟩ * u ⟨2 * i.val + 1, _⟩ = 0 at hi
  change u j = 0
  have hj : j = ⟨2 * i.val, by omega⟩ ∨ j = ⟨2 * i.val + 1, by omega⟩ := by
    rcases (show j.val = 2 * (j.val / 2) ∨ j.val = 2 * (j.val / 2) + 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases hj with hj | hj <;> rw [hj] <;> nlinarith [sq_nonneg (u ⟨2 * i.val, by omega⟩),
    sq_nonneg (u ⟨2 * i.val + 1, by omega⟩)]

theorem oddT (k : ℕ) (B : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ) → ℝ)
    (h : IsCE2Cocycle (fun _ _ => 0) B) : ∃ u ≠ 0, u ∈ sympKernel B := by
  let n := Fin (2 * k + 1)
  let b := Pi.basisFun ℝ n
  let A : Matrix n n ℝ := fun i j => B (b i) (b j)
  have sk : A.transpose = -A := by
    ext i j
    exact skew h.1.1 h.1.2.2.1 h.2.1 (b j) (b i)
  have hd := congrArg Matrix.det sk
  rw [Matrix.det_transpose, Matrix.det_neg] at hd
  change A.det = (-1 : ℝ) ^ (Fintype.card (Fin (2 * k + 1))) * A.det at hd
  rw [Fintype.card_fin, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hd
  obtain ⟨u, hu, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr (show A.det = 0 by linarith)
  refine ⟨u, hu, ?_⟩
  have he (x : n → ℝ) : ∑ i, x i • b i = x := by
    simpa only [b, Pi.basisFun_repr] using b.sum_repr x
  have hb (i : n) : B u (b i) = 0 := by
    have H := congrFun hz i
    change (∑ j, u j * B (b j) (b i)) = 0 at H
    calc
      B u (b i) = leftMap B h.1 (b i) (∑ j, u j • b j) := by rw [he]; rfl
      _ = 0 := by rw [map_sum]; simpa only [map_smul, smul_eq_mul, leftMap, LinearMap.coe_mk, AddHom.coe_mk] using H
  intro y
  change rightMap B h.1 u y = 0
  rw [← he y, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul]
  change y i * B u (b i) = 0
  rw [hb, mul_zero]

theorem product (k : ℕ) (w : E) (hw : w ≠ 0) :
    let B := fun (a b : (Fin (2 * k) → ℝ) × E) =>
      torusStdForm k a.1 b.1 + kksForm so3Bracket so3Dot w a.2 b.2
    IsCE2Cocycle (fun a b : (Fin (2 * k) → ℝ) × E => (0, so3Bracket a.2 b.2)) B ∧
    ∀ z s, (z, s) ∈ sympKernel B ↔ z = 0 ∧ ∃ c : ℝ, s = c • w := by
  dsimp only
  let F := torusStdForm k
  let G := kksForm so3Bracket so3Dot w
  have f := (evenT k).1
  have g := (kks so3Bracket so3Dot soLie soInner).1 w
  have f₀ (x) : torusStdForm k 0 x = 0 := (leftMap F f.1 x).map_zero
  have f₀' (x) : F x 0 = 0 := (rightMap F f.1 x).map_zero
  have g₀' (x) : G x 0 = 0 := (rightMap G g.1 x).map_zero
  constructor
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> intros
    all_goals simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      f.1.1, f.1.2.1, f.1.2.2.1, f.1.2.2.2, g.1.1, g.1.2.1, g.1.2.2.1, g.1.2.2.2,
      f.2.1, g.2.1, f₀, zero_add, add_mul, mul_add]
    all_goals first | exact g.2.2 _ _ _ | ring
  intro z s
  rw [← crossKernel w s hw]
  constructor
  · intro h
    refine ⟨(evenT k).2 z (fun y => ?_), fun y => ?_⟩
    · have hh : F z y + G s 0 = 0 := h (y, 0)
      rwa [g₀', add_zero] at hh
    · have hh : F z 0 + G s y = 0 := h (0, y)
      rwa [f₀', zero_add] at hh
  · rintro ⟨rfl, hs⟩ ⟨y, x⟩
    change F 0 y + G s x = 0
    rw [show F 0 y = 0 from f₀ y, zero_add]
    exact hs x

end OMA.P_mo_155086

open OMA.P_mo_155086

theorem OMA.solution : type_of% @OMA.S_mo_155086.main := by
  refine ⟨split, fun _ _ _ => kks, ⟨⟨soLie, soPerfect, soInner⟩, whitehead, ?_, product⟩, evenT, oddT⟩
  intro w
  refine ⟨?_, fun hw x => crossKernel w x hw, (kks so3Bracket so3Dot soLie soInner).2.2.2 ⟨e₁, ?_⟩ w⟩
  · rintro rfl x y
    simp [kksForm, so3Dot]
  · intro h
    have hh := congrArg Prod.fst h
    norm_num [e₁] at hh
