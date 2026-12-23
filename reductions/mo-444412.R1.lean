import OMAStatements.S_mo_444412

/-!
Weak Strassen for complex 3-tensors: an arithmetic reduction.
Credit: XIE JIN (@DrJinXIE), with OpenAI Codex.
Source: https://mathoverflow.net/questions/444412

Motivation: Arithmetic tensor geometry (OpenAI, 11 December 2026),
the proof of the modular preorder lemma (integral representatives by
rescaling) and the direct sum and restriction operations. Here all ranks are
ordinary complex tensor ranks. No spectral additivity for these ranks
is assumed. Neither of the two hypotheses is claimed as a consequence
of the comparison theorem.
-/

namespace OMA.R_mo_444412_R1

open OMA.S_mo_444412

/-- Simultaneous specialization. Preserve both individual ranks and
the upper bound for their direct sum, in the same formats. -/
def H1 : Prop :=
  ∀ {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f),
    ∃ (A : Tensor3 a b c) (B : Tensor3 d e f),
      (∀ i j k, IsAlgebraic ℚ (A i j k)) ∧ (∀ i j k, IsAlgebraic ℚ (B i j k)) ∧
      rank A = rank X ∧ rank B = rank Y ∧ rank (dsum A B) ≤ rank (dsum X Y)

/-- The uniform gain only for equal ranks and algebraic integer entries. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ {a b c d e f : ℕ} (A : Tensor3 a b c) (B : Tensor3 d e f),
    (∀ i j k, IsIntegral ℤ (A i j k)) → (∀ i j k, IsIntegral ℤ (B i j k)) →
    rank A = rank B → (1 + δ) * (rank A : ℝ) ≤ rank (dsum A B)

lemma decomp {a b c : ℕ} (T : Tensor3 a b c) :
    ∃ (u : Fin (rank T) → Fin a → ℂ) (v : Fin (rank T) → Fin b → ℂ)
      (w : Fin (rank T) → Fin c → ℂ), ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k := by
  classical
  let S := {n : ℕ | ∃ (x : Fin n → Fin a → ℂ) (y : Fin n → Fin b → ℂ)
    (z : Fin n → Fin c → ℂ), ∀ i j k, T i j k = ∑ l, x l i * y l j * z l k}
  change sInf S ∈ S
  apply Nat.sInf_mem
  let I := Fin a × Fin b × Fin c
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun l i => if (e l).1 = i then 1 else 0,
    fun l j => if (e l).2.1 = j then 1 else 0, fun l k => if (e l).2.2 = k then
      T (e l).1 (e l).2.1 k else 0, ?_⟩
  intro i j k
  rw [← Equiv.sum_comp e.symm]
  simp [I, Fintype.sum_prod_type, ite_mul, mul_ite]

lemma bound {a b c r : ℕ} (T : Tensor3 a b c)
    (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ) (w : Fin r → Fin c → ℂ)
    (h : ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k) : rank T ≤ r :=
  Nat.sInf_le (show r ∈ {n | ∃ (x : Fin n → Fin a → ℂ) (y : Fin n → Fin b → ℂ)
    (z : Fin n → Fin c → ℂ), ∀ i j k, T i j k = ∑ l, x l i * y l j * z l k} from ⟨u,v,w,h⟩)

lemma scale_le {a b c : ℕ} (x : ℂ) (T : Tensor3 a b c) : rank (x • T) ≤ rank T := by
  obtain ⟨u,v,w,h⟩ := decomp T
  apply bound _ (fun l i => x * u l i) v w
  intro i j k
  change x * T i j k = _
  rw [h, Finset.mul_sum]
  simp only [mul_assoc]

lemma scale_eq {a b c : ℕ} {x : ℂ} (hx : x ≠ 0) (T : Tensor3 a b c) :
    rank (x • T) = rank T := by
  refine le_antisymm (scale_le _ _) ?_
  simpa only [inv_smul_smul₀ hx] using scale_le x⁻¹ (x • T)

lemma dsum_scale {a b c d e f : ℕ} (x : ℂ) (X : Tensor3 a b c) (Y : Tensor3 d e f) :
    dsum (x • X) (x • Y) = x • dsum X Y := by
  funext i j k
  refine Fin.addCases ?_ ?_ i <;> intro p <;>
    refine Fin.addCases ?_ ?_ j <;> intro q <;>
    refine Fin.addCases ?_ ?_ k <;> intro r <;> simp [dsum]

lemma dsum_sub {a b c d e f : ℕ} (X U : Tensor3 a b c) (Y V : Tensor3 d e f) :
    dsum (X - U) (Y - V) = dsum X Y + (-1 : ℂ) • dsum U V := by
  funext i j k
  refine Fin.addCases ?_ ?_ i <;> intro p <;>
    refine Fin.addCases ?_ ?_ j <;> intro q <;>
    refine Fin.addCases ?_ ?_ k <;> intro r <;> simp [dsum, sub_eq_add_neg]

lemma rank_add {a b c : ℕ} (X Y : Tensor3 a b c) : rank (X + Y) ≤ rank X + rank Y := by
  obtain ⟨u, v, w, hx⟩ := decomp X
  obtain ⟨u', v', w', hy⟩ := decomp Y
  refine bound (X + Y)
    (Fin.addCases (motive := fun _ => Fin a → ℂ) u u')
    (Fin.addCases (motive := fun _ => Fin b → ℂ) v v')
    (Fin.addCases (motive := fun _ => Fin c → ℂ) w w') ?_
  intro i j k
  simp [Fin.sum_univ_add, hx, hy]

lemma rank_sum {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f) :
    rank (dsum X Y) ≤ rank X + rank Y := by
  obtain ⟨u, v, w, hx⟩ := decomp X
  obtain ⟨u', v', w', hy⟩ := decomp Y
  let pad {m n : ℕ} (x : Fin (rank X) → Fin m → ℂ) (y : Fin (rank Y) → Fin n → ℂ) :
      Fin (rank X + rank Y) → Fin (m + n) → ℂ :=
    Fin.addCases (motive := fun _ => Fin (m + n) → ℂ)
      (fun l => Fin.addCases (motive := fun _ => ℂ) (x l) (fun _ => 0))
      (fun l => Fin.addCases (motive := fun _ => ℂ) (fun _ => 0) (y l))
  refine bound (dsum X Y) (pad u u') (pad v v') (pad w w') ?_
  intro i j k
  cases i using Fin.addCases <;> cases j using Fin.addCases <;> cases k using Fin.addCases <;>
    simp [dsum, pad, Fin.sum_univ_add, hx, hy]

lemma rank_max {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f) :
    max (rank X) (rank Y) ≤ rank (dsum X Y) := by
  obtain ⟨u, v, w, h⟩ := decomp (dsum X Y)
  refine max_le ?_ ?_
  · refine bound X (fun l i => u l (Fin.castAdd d i)) (fun l j => v l (Fin.castAdd e j))
      (fun l k => w l (Fin.castAdd f k)) ?_
    intro i j k
    simpa [dsum] using h (Fin.castAdd d i) (Fin.castAdd e j) (Fin.castAdd f k)
  · refine bound Y (fun l i => u l (Fin.natAdd a i)) (fun l j => v l (Fin.natAdd b j))
      (fun l k => w l (Fin.natAdd c k)) ?_
    intro i j k
    simpa [dsum] using h (Fin.natAdd a i) (Fin.natAdd b j) (Fin.natAdd c k)


lemma clear_pair {I J : Type} [Fintype I] [Fintype J] (x : I → ℂ) (y : J → ℂ)
    (hx : ∀ i, IsAlgebraic ℚ (x i)) (hy : ∀ j, IsAlgebraic ℚ (y j)) :
    ∃ d : ℂ, d ≠ 0 ∧ (∀ i, IsIntegral ℤ (d * x i)) ∧ (∀ j, IsIntegral ℤ (d * y j)) := by
  classical
  let z : I ⊕ J → ℂ := Sum.elim x y
  have hz : ∀ k, IsAlgebraic ℤ (z k) := by
    intro k
    apply (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr
    cases k with
    | inl i => exact hx i
    | inr j => exact hy j
  choose r hr hint using fun k => (hz k).exists_integral_multiple
  let d : ℤ := ∏ k, r k
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hr k
  have h : ∀ k, IsIntegral ℤ ((d : ℂ) * z k) := by
    intro k
    rw [← zsmul_eq_mul, show d = _ from (Finset.prod_erase_mul _ r (Finset.mem_univ k)).symm,
      mul_smul]
    exact (hint k).smul _
  exact ⟨d, Int.cast_ne_zero.mpr hd, fun i => h (.inl i), fun j => h (.inr j)⟩

/-- Delete the last summands of a shortest decomposition. The retained
part has exactly the prescribed rank, including at the two endpoints. -/
lemma trim_rank {a b c : ℕ} (T : Tensor3 a b c) (s : ℕ) (hs : s ≤ rank T) :
    ∃ U : Tensor3 a b c, rank (T - U) = s ∧ rank U + s = rank T := by
  obtain ⟨u, v, w, h⟩ : ∃ (u : Fin (s + (rank T - s)) → Fin a → ℂ)
      (v : Fin (s + (rank T - s)) → Fin b → ℂ) (w : Fin (s + (rank T - s)) → Fin c → ℂ),
      ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k := by
    rw [Nat.add_sub_of_le hs]
    exact decomp T
  let U : Tensor3 a b c := fun i j k =>
    ∑ l : Fin (rank T - s), u (Fin.natAdd s l) i * v (Fin.natAdd s l) j * w (Fin.natAdd s l) k
  have hU : rank U ≤ rank T - s := bound U (fun l => u (Fin.natAdd s l))
    (fun l => v (Fin.natAdd s l)) (fun l => w (Fin.natAdd s l)) (fun _ _ _ => rfl)
  have hV : rank (T - U) ≤ s := by
    refine bound _ (fun l : Fin s => u (Fin.castAdd (rank T - s) l))
      (fun l => v (Fin.castAdd (rank T - s) l)) (fun l => w (Fin.castAdd (rank T - s) l)) ?_
    intro i j k
    change T i j k - U i j k = _
    rw [h, Fin.sum_univ_add, add_sub_cancel_right]
  have hT := rank_add (T - U) U
  rw [sub_add_cancel] at hT
  exact ⟨U, by omega, by omega⟩

/-- Specialize a balanced pair, then clear a single common denominator.
This preserves the ordinary complex rank of all three tensors. -/
lemma balanced (h₁ : H1) (h₂ : H2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a b c d e f : ℕ} (X : Tensor3 a b c) (Y : Tensor3 d e f),
      rank X = rank Y → (1 + δ) * (rank X : ℝ) ≤ rank (dsum X Y) := by
  obtain ⟨δ, hδ, hi⟩ := h₂
  refine ⟨δ, hδ, ?_⟩
  intro a b c d e f X Y hxy
  obtain ⟨A, B, ha, hb, hA, hB, hAB⟩ := h₁ X Y
  obtain ⟨z, hz, hzA, hzB⟩ := clear_pair
    (fun p : Fin a × Fin b × Fin c => A p.1 p.2.1 p.2.2)
    (fun p : Fin d × Fin e × Fin f => B p.1 p.2.1 p.2.2)
    (fun p => ha _ _ _) (fun p => hb _ _ _)
  have h := hi (z • A) (z • B) (fun i j k => hzA (i,j,k)) (fun i j k => hzB (i,j,k))
    (by rw [scale_eq hz, scale_eq hz, hA, hB, hxy])
  rw [scale_eq hz, hA, dsum_scale, scale_eq hz] at h
  exact h.trans (Nat.cast_le.mpr hAB)

/-- With m the smaller rank and D the direct-sum rank, truncation costs
at most the difference of the ranks. Thus (2+δ)m ≤ 2D. Combining this
with the larger rank being at most D gives the explicit uniform gain. -/
lemma gain {δ m M D : ℝ} (hδ : 0 < δ) (hM : M ≤ D)
    (ht : (1 + δ) * m ≤ D + (M - m)) :
    (1 / 2 + δ / (2 * (4 + δ))) * (m + M) ≤ D := by
  have hp : 0 < 4 + δ := by positivity
  rw [show (1 / 2 + δ / (2 * (4 + δ))) = (2 + δ) / (4 + δ) by field_simp; ring,
    div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hM (le_of_lt hδ)]

theorem main : H1 → H2 → type_of% @OMA.S_mo_444412.main := by
  intro h₁ h₂
  obtain ⟨δ, hδ, hbal⟩ := balanced h₁ h₂
  refine ⟨δ / (2 * (4 + δ)), by positivity, ?_⟩
  intro a b c d e f X Y
  let m := min (rank X) (rank Y)
  let M := max (rank X) (rank Y)
  obtain ⟨U, hX, hU⟩ := trim_rank X m (min_le_left _ _)
  obtain ⟨V, hY, hV⟩ := trim_rank Y m (min_le_right _ _)
  have ht := hbal (X - U) (Y - V) (hX.trans hY.symm)
  rw [hX, dsum_sub] at ht
  have hu : rank (dsum X Y + (-1 : ℂ) • dsum U V) + m ≤ rank (dsum X Y) + M := by
    have ha := rank_add (dsum X Y) ((-1 : ℂ) • dsum U V)
    have hb := scale_le (-1 : ℂ) (dsum U V)
    have hc := rank_sum U V
    have hs : m + M = rank X + rank Y := min_add_max _ _
    omega
  have hreal : (rank (dsum X Y + (-1 : ℂ) • dsum U V) : ℝ) + m ≤
      (rank (dsum X Y) : ℝ) + M := by exact_mod_cast hu
  have hmax : (M : ℝ) ≤ rank (dsum X Y) := Nat.cast_le.mpr (rank_max X Y)
  have hs : (m : ℝ) + M = (rank X : ℝ) + rank Y := by
    exact_mod_cast (show m + M = rank X + rank Y from min_add_max _ _)
  rw [← hs]
  exact gain hδ hmax (ht.trans (by linarith only [hreal]))

end OMA.R_mo_444412_R1
