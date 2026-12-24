import OMAStatements.S_mo_288054
import Mathlib

-- Problem: mo-288054
-- Upstream: https://mathoverflow.net/questions/288054
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_288054
namespace OMA.Aux_mo_288054

lemma negZ (A : AbGroup) : A.neg A.zero = A.zero := by
  simpa only [A.add_zero] using A.neg_add_cancel A.zero

lemma nested (A : AbGroup) (m : List A.carrier → A.carrier) (xs : List A.carrier)
    (h : ∀ r s : Nat, r + s ≤ xs.length →
      m (xs.take r ++ [m ((xs.drop r).take s)] ++ xs.drop (r+s)) = A.zero) :
    stasheffSum A m xs = A.zero := by
  have hi (r s : Nat) (hs : r+s ≤ xs.length) : stasheffInner A m xs r s = A.zero := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [stasheffInner, ih (by omega)]
      simp only [h r (s+1) hs, signMul, negZ, ite_self, A.add_zero]
  have ho (r : Nat) (hr : r ≤ xs.length) : stasheffOuter A m xs r = A.zero := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [stasheffOuter, ih (by omega), hi r _ (by omega), A.add_zero]
  exact ho _ le_rfl

variable (D : DgAlg)

lemma dz (xs : List D.G.A.carrier) (h : D.G.A.zero ∈ xs) : dgOp D xs = D.G.A.zero := by
  match xs with
  | [] => rfl
  | [x] => simp only [List.mem_singleton] at h; subst x; exact D.d_zero
  | [x,y] =>
    simp at h
    rcases h with rfl | rfl
    · exact D.mul_zero_left _
    · exact D.mul_zero_right _
  | _::_::_::_ => rfl

lemma dl (xs : List D.G.A.carrier) (h : 2 < xs.length) : dgOp D xs = D.G.A.zero := by
  match xs with
  | _::_::_::_ => rfl
  | [] | [_] | [_,_] => simp at h

lemma dsum (xs : List D.G.A.carrier) (_ : 1 ≤ xs.length) :
    stasheffSum D.G.A (dgOp D) xs = D.G.A.zero := by
  by_cases hn : 4 ≤ xs.length
  · apply nested
    intro r s hs
    by_cases h : s > 2
    · apply dz
      rw [dl D ((xs.drop r).take s) (by simp only [List.length_take, List.length_drop]; omega)]
      simp
    · apply dl
      simp only [List.length_append, List.length_take, List.length_drop, List.length_cons,
        List.length_nil]
      omega
  match xs with
  | [] => rfl
  | [x] => exact (D.G.A.zero_add _).trans ((D.G.A.zero_add _).trans (D.d_sq x))
  | [x,y] =>
    change D.G.A.add (D.G.A.add D.G.A.zero (D.G.A.add
      (D.G.A.add D.G.A.zero (D.G.A.neg (D.mul (D.d x) y))) (D.d (D.mul x y))))
      (D.G.A.add D.G.A.zero (D.G.A.neg (D.mul x (D.d y)))) = _
    simp only [D.G.A.zero_add, D.leibniz, ← D.G.A.add_assoc, D.G.A.neg_add_cancel]
    rw [D.G.A.add_comm, D.G.A.neg_add_cancel]
  | [x,y,z] =>
    simp [stasheffSum, stasheffOuter, stasheffInner, signMul, dgOp, D.d_zero,
      D.G.A.zero_add, D.G.A.add_zero, D.mul_assoc, D.G.A.neg_add_cancel]
  | _::_::_::_::_ => simp at hn

lemma ddeg (ds : List Int) (xs : List D.G.A.carrier) (h : HasDegrees D.G ds xs) :
    D.G.inDeg (listSum ds + 2 - (xs.length : Int)) (dgOp D xs) := by
  match xs with
  | [] => exact D.G.zero_inDeg _
  | [x] =>
    match ds with
    | [k] =>
      simp only [listSum, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_zero,
        Nat.cast_one, dgOp]
      convert D.d_deg k x (And.left h) using 1; ring
    | [] | _::_::_ => simp [HasDegrees] at h
  | [x,y] =>
    match ds with
    | [k,l] =>
      simp only [HasDegrees] at h
      simp only [listSum, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_zero,
        Nat.cast_one, dgOp]
      convert D.mul_deg k l x y h.1 h.2.1 using 1; ring
    | [] | [_] | _::_::_::_ => simp [HasDegrees] at h
  | _::_::_::_ => exact D.G.zero_inDeg _

lemma bounds {G : GradedAb} {a b : Int} (hb : IsBoundedIn G a b)
    (ds : List Int) (xs : List G.A.carrier) (h : HasDegrees G ds xs)
    (hz : G.A.zero ∉ xs) :
    xs.length * a ≤ listSum ds ∧ listSum ds ≤ xs.length * b := by
  induction xs generalizing ds with
  | nil => cases ds <;> simp [HasDegrees, listSum] at *
  | cons x xs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [HasDegrees] at h
      simp at hz
      have hd : ¬ (d < a ∨ b < d) := fun he => hz.1 (hb d x he h.1).symm
      obtain ⟨hl,hu⟩ := ih ds h.2 hz.2
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, listSum]
      omega

lemma pzero (xs : List (Int × Int)) (h : ∃ p ∈ xs, p.1 = 0) : prodFst xs = 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨p,hp,e⟩ := h
    rcases List.mem_cons.mp hp with rfl | ht
    · simp [prodFst,e]
    · simp [prodFst,ih ⟨p,ht,e⟩]

lemma iz (xs : List (Int × Int)) (h : ∃ p ∈ xs, p.1 = 0) : infMasseyOp xs = (0,0) := by
  simp [infMasseyOp, pzero xs h]

lemma ones (ds : List Int) (xs : List (Int × Int)) (h : HasDegrees deg12Graded ds xs)
    (hz : ¬ ∃ p ∈ xs, p.1 = 0) : listSum ds = xs.length := by
  induction xs generalizing ds with
  | nil => cases ds <;> simp [HasDegrees, listSum] at *
  | cons x xs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [HasDegrees] at h
      have hx : x.1 ≠ 0 := fun e => hz ⟨x, by simp, e⟩
      have hd : d = 1 := by
        rcases h.1 with h1 | h2 | h3
        · exact h1.1
        · exact (hx h2.2).elim
        · exact (hx h3.1).elim
      have ht := ih ds h.2 (fun ⟨p,hp,e⟩ => hz ⟨p,List.mem_cons_of_mem _ hp,e⟩)
      simp [listSum, hd, ht, add_comm]

def exampleAlg : AInfAlg deg12Graded where
  m := infMasseyOp
  m_zero_arg xs h := iz xs ⟨(0,0),h,rfl⟩
  m_deg ds xs h := by
    change List (Int × Int) at xs
    by_cases hz : ∃ p ∈ xs, p.1 = 0
    · rw [iz xs hz]
      exact deg12Graded.zero_inDeg _
    rw [ones ds xs h hz]
    right
    left
    exact ⟨by change (xs.length : Int) + 2 - xs.length = 2; ring, by simp [infMasseyOp, apply_ite]⟩
  stasheff xs _ := by
    change List (Int × Int) at xs
    apply nested
    intro r s _
    apply iz
    refine ⟨infMasseyOp ((xs.drop r).take s), ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
    · simp [infMasseyOp, apply_ite]

lemma rep (n : Nat) :
    HasDegrees deg12Graded (List.replicate n 1) (List.replicate n (1,0)) ∧
    prodFst (List.replicate n (1,0)) = 1 := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ]
    exact ⟨⟨Or.inl ⟨rfl,rfl⟩,ih.1⟩,by simp [prodFst,ih.2]⟩

end OMA.Aux_mo_288054
open OMA.Aux_mo_288054

theorem OMA.solution : type_of% @OMA.S_mo_288054.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro D
    refine ⟨ddeg D, dsum D, ?_⟩
    intro a b hb
    let B : AInfAlg D.G := ⟨dgOp D,dz D,ddeg D,dsum D⟩
    have hc : IsAFinCutoff B 2 := fun _ xs _ h => dl D xs h
    exact ⟨B,rfl,hc,⟨a,b,hb⟩,2,hc⟩
  · intro G B a b ha hb
    have vanish (ds : List Int) (xs : List G.A.carrier) (h : HasDegrees G ds xs)
        (hn : b < (xs.length : Int) * (a - 1) + 2) : B.m xs = G.A.zero := by
      by_cases hz : G.A.zero ∈ xs
      · exact B.m_zero_arg xs hz
      have hl := (bounds hb ds xs h hz).1
      apply hb _ _ (Or.inr _) (B.m_deg ds xs h)
      linarith
    refine ⟨vanish, ⟨a,b,hb⟩, b.toNat, ?_⟩
    intro ds xs h hn
    apply vanish ds xs h
    have ht : b < (xs.length : Int) := by omega
    nlinarith [mul_nonneg (Int.natCast_nonneg xs.length) (show 0 ≤ a - 2 by omega)]
  · intro G B a b hu hb
    have vanish (ds : List Int) (xs : List G.A.carrier) (h : HasDegrees G ds xs)
        (hn : 2 - (xs.length : Int) * (1 - b) < a) : B.m xs = G.A.zero := by
      by_cases hz : G.A.zero ∈ xs
      · exact B.m_zero_arg xs hz
      have hl := (bounds hb ds xs h hz).2
      apply hb _ _ (Or.inl _) (B.m_deg ds xs h)
      linarith
    refine ⟨vanish, ⟨a,b,hb⟩, (2-a).toNat, ?_⟩
    intro ds xs h hn
    apply vanish ds xs h
    have ht : 2-a < (xs.length : Int) := by omega
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg xs.length) hu]
  · refine ⟨exampleAlg,rfl,fun _ => rfl,?_,?_⟩
    · intro d p hd hp
      rcases hp with h | h | h
      · have := h.1; omega
      · have := h.1; omega
      · exact Prod.ext h.1 h.2
    · rintro ⟨_,N,hN⟩
      have he := hN _ _ (rep (N+2)).1 (by change N < (List.replicate (N+2) ((1,0) : Int × Int)).length; rw [List.length_replicate]; omega)
      change infMasseyOp (List.replicate (N+2) (1,0)) = (0,0) at he
      simp [infMasseyOp, (rep (N+2)).2] at he
