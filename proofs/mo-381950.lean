import OMAStatements.S_mo_381950
import Mathlib.Tactic.Linarith

open OMA.S_mo_381950

namespace OMA.P_mo_381950

theorem g_mul_inv (G : Grp) (a : G.carrier) : G.mul a (G.inv a) = G.one := by
  have h1 : G.mul a (G.inv a)
      = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) (G.mul a (G.inv a)) := by
    rw [G.mul_left_inv, G.one_mul]
  rw [h1, G.mul_assoc, ← G.mul_assoc (G.inv a) a (G.inv a), G.mul_left_inv, G.one_mul,
    G.mul_left_inv]

theorem g_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.mul_left_inv G.one
  rwa [G.mul_one] at h

theorem g_inv_mul_cancel_left (G : Grp) (a b : G.carrier) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]

theorem g_mul_inv_cancel_left (G : Grp) (a b : G.carrier) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, g_mul_inv, G.one_mul]

theorem commSub_rec (G : Grp) (S : G.carrier → Prop) (P : G.carrier → Prop)
    (h1 : P G.one) (hg : ∀ a b, S a → S b → P (comm G a b))
    (hm : ∀ x y, P x → P y → P (G.mul x y)) (hi : ∀ x, P x → P (G.inv x)) :
    ∀ x, CommSub G S x → P x := by
  intro x hx
  induction hx with
  | one => exact h1
  | gen a b ha hb => exact hg a b ha hb
  | mul _ _ ihx ihy => exact hm _ _ ihx ihy
  | inv _ ih => exact hi _ ih

theorem commSub_triv (G : Grp) (S : G.carrier → Prop)
    (h : ∀ a b, S a → S b → comm G a b = G.one) :
    ∀ x, CommSub G S x → x = G.one := by
  apply commSub_rec G S (fun x => x = G.one) rfl h
  · intro x y hx hy
    rw [hx, hy, G.one_mul]
  · intro x hx
    rw [hx, g_inv_one]

theorem part2 (G : Grp) :
      ((∀ a b : G.carrier, G.mul a b = G.mul b a) ↔
       (∀ x : G.carrier, derivedSeries G 1 x → x = G.one)) ∧
      ((∀ x : G.carrier, derivedSeries G 1 x) → ∀ n x, derivedSeries G n x) := by
  refine ⟨⟨fun hab => ?_, fun h => ?_⟩, fun hP => ?_⟩
  · intro x hx
    change CommSub G (derivedSeries G 0) x at hx
    refine commSub_triv G _ (fun a b _ _ => ?_) x hx
    unfold OMA.S_mo_381950.comm
    rw [hab a b, G.mul_assoc, G.mul_assoc, g_mul_inv_cancel_left, g_mul_inv]
  · intro a b
    have h1 : G.mul (G.mul (G.mul a b) (G.inv a)) (G.inv b) = G.one :=
      h (comm G a b) (CommSub.gen a b True.intro True.intro)
    calc G.mul a b
        = G.mul (G.mul (G.mul (G.mul a b) (G.inv a)) (G.inv b)) (G.mul b a) := by
          rw [G.mul_assoc, G.mul_assoc, G.mul_assoc, g_inv_mul_cancel_left,
            G.mul_left_inv, G.mul_one]
      _ = G.mul b a := by rw [h1, G.one_mul]
  · intro n
    induction n with
    | zero => intro x; exact True.intro
    | succ n ih =>
      intro x
      change CommSub G (derivedSeries G n) x
      have he : derivedSeries G n = derivedSeries G 0 :=
        funext fun y => propext ⟨fun _ => True.intro, fun _ => ih y⟩
      rw [he]
      exact hP x

abbrev c3 (a b : Fin 6) : Fin 6 := s3Mul (s3Mul (s3Mul a b) (s3Inv a)) (s3Inv b)
abbrev c8 (a b : Fin 8) : Fin 8 := q8Mul (q8Mul (q8Mul a b) (q8Inv a)) (q8Inv b)

theorem s3_nc : ∃ a b : Fin 6, s3Mul a b ≠ s3Mul b a := by decide
theorem s3_gen : ∀ a b : Fin 6, (c3 a b).val % 2 = 0 := by decide
theorem s3_mul : ∀ x y : Fin 6, x.val % 2 = 0 → y.val % 2 = 0 → (s3Mul x y).val % 2 = 0 := by
  decide
theorem s3_inv : ∀ x : Fin 6, x.val % 2 = 0 → (s3Inv x).val % 2 = 0 := by decide
theorem s3_ex : ∀ x : Fin 6, x.val % 2 = 0 → ∃ a b : Fin 6, c3 a b = x := by decide
theorem s3_two : ∀ a b : Fin 6, a.val % 2 = 0 → b.val % 2 = 0 → (c3 a b).val = 0 := by decide

theorem q8_nc : ∃ a b : Fin 8, q8Mul a b ≠ q8Mul b a := by decide
theorem q8_gen : ∀ a b : Fin 8, (c8 a b).val < 2 := by decide
theorem q8_mul : ∀ x y : Fin 8, x.val < 2 → y.val < 2 → (q8Mul x y).val < 2 := by decide
theorem q8_inv : ∀ x : Fin 8, x.val < 2 → (q8Inv x).val < 2 := by decide
theorem q8_ex : ∀ x : Fin 8, x.val < 2 → ∃ a b : Fin 8, c8 a b = x := by decide
theorem q8_two : ∀ a b : Fin 8, a.val < 2 → b.val < 2 → (c8 a b).val = 0 := by decide
theorem q8_four : ∀ x : Fin 8, (q8Mul (q8Mul x x) (q8Mul x x)).val = 0 := by decide

theorem s3_d1 : ∀ x : S3Grp.carrier, derivedSeries S3Grp 1 x ↔ x.val % 2 = 0 := by
  intro x
  constructor
  · intro hx
    change CommSub S3Grp (derivedSeries S3Grp 0) x at hx
    exact commSub_rec S3Grp _ (fun x : Fin 6 => x.val % 2 = 0) rfl
      (fun a b _ _ => s3_gen a b) (fun x y hx hy => s3_mul x y hx hy)
      (fun x hx => s3_inv x hx) x hx
  · intro hx
    obtain ⟨a, b, h⟩ := s3_ex x hx
    rw [← h]
    exact CommSub.gen (G := S3Grp) a b True.intro True.intro

theorem q8_d1 : ∀ x : Q8Grp.carrier, derivedSeries Q8Grp 1 x ↔ x.val < 2 := by
  intro x
  constructor
  · intro hx
    change CommSub Q8Grp (derivedSeries Q8Grp 0) x at hx
    exact commSub_rec Q8Grp _ (fun x : Fin 8 => x.val < 2) (by decide)
      (fun a b _ _ => q8_gen a b) (fun x y hx hy => q8_mul x y hx hy)
      (fun x hx => q8_inv x hx) x hx
  · intro hx
    obtain ⟨a, b, h⟩ := q8_ex x hx
    rw [← h]
    exact CommSub.gen (G := Q8Grp) a b True.intro True.intro

end OMA.P_mo_381950

open OMA.P_mo_381950 in
theorem OMA.solution : type_of% @OMA.S_mo_381950.main := by
  refine ⟨⟨?_, ?_, ?_⟩, part2, ⟨?_, s3_d1, ?_, ?_, q8_d1, ?_, ?_⟩, ?_⟩
  · intro d r ρ δ h1 h2
    have h1' : ((d : Int) * d) < 4 * (r : Int) := by exact_mod_cast h1
    have h2' : (r : Int) ≤ d + ρ + δ := by exact_mod_cast h2
    nlinarith
  · intro d r h1 h2
    nlinarith
  · intro d r h1 h2
    nlinarith
  · exact s3_nc
  · intro x hx
    change CommSub S3Grp (derivedSeries S3Grp 1) x at hx
    refine commSub_triv S3Grp _ (fun a b ha hb => ?_) x hx
    exact Fin.ext (s3_two a b ((s3_d1 a).1 ha) ((s3_d1 b).1 hb))
  · exact q8_nc
  · intro x hx
    change CommSub Q8Grp (derivedSeries Q8Grp 1) x at hx
    refine commSub_triv Q8Grp _ (fun a b ha hb => ?_) x hx
    exact Fin.ext (q8_two a b ((q8_d1 a).1 ha) ((q8_d1 b).1 hb))
  · intro x
    exact Fin.ext (q8_four x)
  · intro n hn
    have hc : ∀ a b : (cyclicGrp n hn).carrier,
        (cyclicGrp n hn).mul a b = (cyclicGrp n hn).mul b a := by
      intro a b
      apply Fin.ext
      show (a.val + b.val) % n = (b.val + a.val) % n
      rw [Nat.add_comm]
    exact ⟨hc, ((part2 (cyclicGrp n hn)).1).1 hc⟩
