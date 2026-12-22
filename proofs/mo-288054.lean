import OMAStatements.S_mo_288054
import Mathlib

namespace OMA.P_mo_288054
open OMA.S_mo_288054

instance zz (A : AbGroup) : Zero A.carrier := ⟨A.zero⟩
instance aa (A : AbGroup) : Add A.carrier := ⟨A.add⟩
instance nn (A : AbGroup) : Neg A.carrier := ⟨A.neg⟩

instance acg (A : AbGroup) : AddCommGroup A.carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel := A.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem add_eq (A : AbGroup) (x y : A.carrier) : A.add x y = x + y := rfl
theorem neg_eq (A : AbGroup) (x : A.carrier) : A.neg x = -x := rfl
theorem zero_eq (A : AbGroup) : A.zero = (0 : A.carrier) := rfl

theorem sign_zero (A : AbGroup) (k : ℕ) : signMul A k A.zero = A.zero := by
  unfold signMul
  split_ifs
  · rfl
  · rw [neg_eq, zero_eq, neg_zero]

theorem all_zero (A : AbGroup) (m : List A.carrier → A.carrier) (xs : List A.carrier)
    (h : ∀ r t, r < xs.length → t + 1 ≤ xs.length - r →
      m (xs.take r ++ [m ((xs.drop r).take (t + 1))] ++ xs.drop (r + (t + 1))) = A.zero) :
    stasheffSum A m xs = A.zero := by
  have inner : ∀ r, r < xs.length → ∀ s, s ≤ xs.length - r → stasheffInner A m xs r s = A.zero := by
    intro r hr s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      simp only [stasheffInner]
      rw [ih (by omega), h r s hr hs, sign_zero, A.add_zero]
  have outer : ∀ R, R ≤ xs.length → stasheffOuter A m xs R = A.zero := by
    intro R
    induction R with
    | zero => intro _; rfl
    | succ R ih =>
      intro hR
      simp only [stasheffOuter]
      rw [ih (by omega), inner R (by omega) _ le_rfl, A.add_zero]
  exact outer _ le_rfl

theorem dgOp_long (D : DgAlg) (L : List D.G.A.carrier) (h : 3 ≤ L.length) :
    dgOp D L = D.G.A.zero := by
  match L, h with
  | _ :: _ :: _ :: _, _ => rfl

theorem dgOp_mem (D : DgAlg) (L : List D.G.A.carrier) (h : D.G.A.zero ∈ L) :
    dgOp D L = D.G.A.zero := by
  match L, h with
  | [x], h =>
    simp only [List.mem_singleton] at h
    rw [dgOp, ← h, D.d_zero]
  | [x, y], h =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · rw [dgOp, ← h, D.mul_zero_left]
    · rw [dgOp, ← h, D.mul_zero_right]
  | [], _ => rfl
  | _ :: _ :: _ :: _, _ => rfl

theorem dg_deg (D : DgAlg) (ds : List Int) (xs : List D.G.A.carrier)
    (h : HasDegrees D.G ds xs) : D.G.inDeg (listSum ds + 2 - (xs.length : Int)) (dgOp D xs) := by
  match ds, xs, h with
  | [d], [x], h =>
    simp only [HasDegrees] at h
    have := D.d_deg d x h.1
    simp only [listSum, dgOp, List.length_singleton]
    convert this using 2; push_cast; ring
  | [d, e], [x, y], h =>
    simp only [HasDegrees] at h
    have := D.mul_deg d e x y h.1 h.2.1
    simp only [listSum, dgOp, List.length_cons, List.length_nil]
    convert this using 2; push_cast; ring
  | [], [], _ => exact D.G.zero_inDeg _
  | _ :: _ :: _ :: _, _ :: _ :: _ :: _, _ => exact D.G.zero_inDeg _
  | [], _ :: _, h => exact absurd h (by simp [HasDegrees])
  | _ :: _, [], h => exact absurd h (by simp [HasDegrees])
  | [_], _ :: _ :: _, h => exact absurd h (by simp [HasDegrees])
  | _ :: _ :: _, [_], h => exact absurd h (by simp [HasDegrees])
  | [_, _], _ :: _ :: _ :: _, h => exact absurd h (by simp [HasDegrees])
  | _ :: _ :: _ :: _, [_, _], h => exact absurd h (by simp [HasDegrees])

theorem dg_stasheff (D : DgAlg) (xs : List D.G.A.carrier) (hl : 1 ≤ xs.length) :
    stasheffSum D.G.A (dgOp D) xs = D.G.A.zero := by
  match xs, hl with
  | [x], _ =>
    simp [stasheffSum, stasheffOuter, stasheffInner, signMul, dgOp, D.d_sq]
    rw [add_eq, add_eq, zero_eq]; simp
  | [x, y], _ =>
    simp [stasheffSum, stasheffOuter, stasheffInner, signMul, dgOp, D.leibniz]
    simp only [add_eq, neg_eq, zero_eq]; abel
  | [x, y, z], _ =>
    simp [stasheffSum, stasheffOuter, stasheffInner, signMul, dgOp, D.mul_assoc, D.d_zero,
      D.mul_zero_left, D.mul_zero_right]
    simp only [add_eq, neg_eq, zero_eq]; abel
  | x :: y :: z :: w :: rest, _ =>
    apply all_zero
    intro r t hr ht
    by_cases h3 : 3 ≤ t + 1
    · apply dgOp_mem
      rw [dgOp_long D _ (by simp only [List.length_take, List.length_drop, List.length_cons] at ht ⊢; omega)]
      simp
    · apply dgOp_long
      simp only [List.length_append, List.length_take, List.length_drop, List.length_singleton]
      simp only [List.length_cons] at hr ht ⊢
      omega

theorem zero_or_all (G : GradedAb) (a b : Int) (hB : IsBoundedIn G a b) :
    ∀ (ds : List Int) (xs : List G.A.carrier), HasDegrees G ds xs →
      G.A.zero ∈ xs ∨ (ds.length = xs.length ∧ ∀ d ∈ ds, a ≤ d ∧ d ≤ b) := by
  intro ds xs
  induction xs generalizing ds with
  | nil =>
    intro h
    match ds, h with
    | [], _ => right; simp
  | cons x xs ih =>
    intro h
    match ds, h with
    | d :: ds, h =>
      simp only [HasDegrees] at h
      by_cases hd : d < a ∨ b < d
      · left; rw [hB d x hd h.1]; simp
      · rcases ih ds h.2 with h' | ⟨hl, h'⟩
        · left; simp [h']
        · right
          refine ⟨by simp [hl], ?_⟩
          intro e he
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · omega
          · exact h' e he

theorem sum_ge (a : Int) : ∀ ds : List Int, (∀ d ∈ ds, a ≤ d) → (ds.length : Int) * a ≤ listSum ds
  | [], _ => by simp [listSum]
  | d :: ds, h => by
    have := sum_ge a ds (fun e he => h e (by simp [he]))
    have := h d (by simp)
    simp only [listSum, List.length_cons]; push_cast; linarith

theorem sum_le (b : Int) : ∀ ds : List Int, (∀ d ∈ ds, d ≤ b) → listSum ds ≤ (ds.length : Int) * b
  | [], _ => by simp [listSum]
  | d :: ds, h => by
    have := sum_le b ds (fun e he => h e (by simp [he]))
    have := h d (by simp)
    simp only [listSum, List.length_cons]; push_cast; linarith

theorem prodFst_append : ∀ L1 L2 : List (Int × Int), prodFst (L1 ++ L2) = prodFst L1 * prodFst L2
  | [], L2 => by simp [prodFst]
  | p :: L1, L2 => by simp [prodFst, prodFst_append L1 L2]; ring

theorem prodFst_mem : ∀ (L : List (Int × Int)) (p : Int × Int), p ∈ L → p.1 = 0 → prodFst L = 0
  | [], _, h, _ => by simp at h
  | q :: L, p, h, hp => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp [prodFst, hp]
    · simp [prodFst, prodFst_mem L p h hp]

theorem massey_fst (xs : List (Int × Int)) : (infMasseyOp xs).1 = 0 := by
  unfold infMasseyOp; split_ifs <;> rfl

theorem massey_deg : ∀ (ds : List Int) (xs : List (Int × Int)), HasDegrees deg12Graded ds xs →
    prodFst xs ≠ 0 → listSum ds = xs.length
  | [], [], _, _ => by simp [listSum]
  | d :: ds, x :: xs, h, hp => by
    simp only [HasDegrees, prodFst] at h hp
    have ih := massey_deg ds xs h.2 (fun h0 => hp (by rw [h0, mul_zero]))
    have hx : x.1 ≠ 0 := fun h0 => hp (by rw [h0, zero_mul])
    rcases h.1 with ⟨rfl, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩
    · simp only [listSum, List.length_cons, ih]; push_cast; ring
    · exact absurd h1 hx
    · exact absurd h1 hx
  | [], _ :: _, h, _ => by simp [HasDegrees] at h
  | _ :: _, [], h, _ => by simp [HasDegrees] at h

theorem rep_deg (n : ℕ) : HasDegrees deg12Graded (List.replicate n 1) (List.replicate n (1, 0)) := by
  induction n with
  | zero => simp [HasDegrees]
  | succ n ih =>
    simp only [List.replicate_succ, HasDegrees]
    exact ⟨Or.inl ⟨rfl, rfl⟩, ih⟩

theorem rep_prod (n : ℕ) : prodFst (List.replicate n ((1 : Int), (0 : Int))) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, prodFst, ih]

theorem massey_outer (L1 L2 : List (Int × Int)) (q : Int × Int) (hq : q.1 = 0) :
    infMasseyOp (L1 ++ [q] ++ L2) = (0, 0) := by
  unfold infMasseyOp
  split_ifs
  · rfl
  · rw [prodFst_append, prodFst_append]
    simp [prodFst, hq]

def masseyB : AInfAlg deg12Graded where
  m := infMasseyOp
  m_zero_arg := by
    intro xs h
    unfold infMasseyOp
    split_ifs
    · rfl
    · rw [prodFst_mem xs _ h rfl]; rfl
  m_deg := by
    intro ds xs h
    unfold infMasseyOp
    split_ifs with hl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · by_cases hp : prodFst xs = 0
      · rw [hp]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · rw [massey_deg ds xs h hp]
        exact Or.inr (Or.inl ⟨add_sub_cancel_left _ _, rfl⟩)
  stasheff := by
    intro xs _
    apply all_zero
    intro r t _ _
    exact massey_outer _ _ _ (massey_fst _)

end OMA.P_mo_288054

open OMA.S_mo_288054 OMA.P_mo_288054 in
/-- dg-algebras satisfy Stasheff by d^2 = 0, Leibniz and associativity (higher terms vanish); boundedness plus degree count forces arity cutoffs; the Massey example has all m_n(e1,...,e1) = e2. -/
theorem OMA.solution : type_of% @OMA.S_mo_288054.main := by
  refine ⟨fun D => ⟨dg_deg D, dg_stasheff D, fun a b hB => ?_⟩, fun G B a b ha hB => ?_,
    fun G B a b hb hB => ?_, ⟨masseyB, rfl, fun x => rfl, ?_, ?_⟩⟩
  · have cut : IsAFinCutoff (⟨dgOp D, dgOp_mem D, dg_deg D, dg_stasheff D⟩ : AInfAlg D.G) 2 :=
      fun ds xs _ hl => dgOp_long D xs hl
    exact ⟨⟨dgOp D, dgOp_mem D, dg_deg D, dg_stasheff D⟩, rfl, cut, ⟨a, b, hB⟩, 2, cut⟩
  · have key : ∀ (ds : List Int) (xs : List G.A.carrier),
        HasDegrees G ds xs → b < (xs.length : Int) * (a - 1) + 2 → B.m xs = G.A.zero := by
      intro ds xs h hlt
      rcases zero_or_all G a b hB ds xs h with h0 | ⟨hl, hall⟩
      · exact B.m_zero_arg xs h0
      · have hs := sum_ge a ds (fun d hd => (hall d hd).1)
        rw [hl] at hs
        exact hB _ _ (Or.inr (by nlinarith)) (B.m_deg ds xs h)
    refine ⟨key, ⟨a, b, hB⟩, b.toNat, fun ds xs h hN => key ds xs h ?_⟩
    have h1 : b ≤ (b.toNat : Int) := Int.self_le_toNat b
    have h2 : ((b.toNat : ℕ) : Int) < (xs.length : Int) := by exact_mod_cast hN
    have h3 : (0 : Int) ≤ xs.length := by positivity
    nlinarith
  · have key : ∀ (ds : List Int) (xs : List G.A.carrier),
        HasDegrees G ds xs → 2 - (xs.length : Int) * (1 - b) < a → B.m xs = G.A.zero := by
      intro ds xs h hlt
      rcases zero_or_all G a b hB ds xs h with h0 | ⟨hl, hall⟩
      · exact B.m_zero_arg xs h0
      · have hs := sum_le b ds (fun d hd => (hall d hd).2)
        rw [hl] at hs
        exact hB _ _ (Or.inl (by nlinarith)) (B.m_deg ds xs h)
    refine ⟨key, ⟨a, b, hB⟩, (2 - a).toNat, fun ds xs h hN => key ds xs h ?_⟩
    have h1 : 2 - a ≤ ((2 - a).toNat : Int) := Int.self_le_toNat _
    have h2 : (((2 - a).toNat : ℕ) : Int) < (xs.length : Int) := by exact_mod_cast hN
    have h3 : (0 : Int) ≤ xs.length := by positivity
    nlinarith
  · intro d x hd hx
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · omega
    · exact Prod.ext h1 h2
  · rintro ⟨_, N, hN⟩
    have hlen : N < (List.replicate (N + 2) ((1, 0) : Int × Int)).length := by simp
    have h1 := hN (List.replicate (N + 2) 1) (List.replicate (N + 2) ((1, 0) : Int × Int))
      (rep_deg (N + 2)) hlen
    have h2 : infMasseyOp (List.replicate (N + 2) ((1, 0) : Int × Int)) = (0, 0) := h1
    unfold infMasseyOp at h2
    rw [if_neg (by simp), rep_prod] at h2
    simp at h2
