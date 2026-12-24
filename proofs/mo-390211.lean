import OMAStatements.S_mo_390211
import Mathlib
-- Credit: @pankajarm
-- Proof: homotopy coherent action on the tensor product via the Serre cube diagonal,
-- verified abstractly in a ring with a graded derivation and transported to EndMap.

namespace OMAh390

inductive Lt where
  | z : Lt
  | o : Lt
  | e : Lt
  deriving DecidableEq

def edeg : List Lt → ℕ
  | [] => 0
  | Lt.z :: w => edeg w
  | Lt.o :: w => edeg w
  | Lt.e :: w => edeg w + 1

def sg (n : ℕ) : ℤ := (-1) ^ n

lemma sg_add (a b : ℕ) : sg (a + b) = sg a * sg b := by unfold sg; rw [pow_add]

lemma sg_mul_self (a : ℕ) : sg a * sg a = 1 := by
  unfold sg; rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma sg_succ (a : ℕ) : sg (a + 1) = - sg a := by unfold sg; rw [pow_succ]; ring

lemma sg_zero : sg 0 = 1 := rfl

lemma sg_comm_sq (a b : ℕ) : sg (a * b + b * a) = 1 := by
  rw [show a * b + b * a = 2 * (a * b) by ring]; unfold sg; rw [pow_mul]; norm_num

def insAt : ℕ → Lt → List Lt → List Lt
  | 0, a, u => a :: u
  | _ + 1, a, [] => [a]
  | k + 1, a, b :: u => b :: insAt k a u

lemma insAt_append (a : Lt) : ∀ (w1 w2 : List Lt), insAt w1.length a (w1 ++ w2) = w1 ++ a :: w2
  | [], _ => rfl
  | b :: w1, w2 => by
    show b :: insAt w1.length a (w1 ++ w2) = b :: (w1 ++ a :: w2)
    rw [insAt_append a w1 w2]

lemma edeg_insAt_z : ∀ (k : ℕ) (u : List Lt), edeg (insAt k Lt.z u) = edeg u
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: u => by
    cases b <;> simp only [insAt, edeg, edeg_insAt_z k u]

lemma edeg_insAt_o : ∀ (k : ℕ) (u : List Lt), edeg (insAt k Lt.o u) = edeg u
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: u => by
    cases b <;> simp only [insAt, edeg, edeg_insAt_o k u]

lemma edeg_append : ∀ (u v : List Lt), edeg (u ++ v) = edeg u + edeg v
  | [], v => by simp [edeg]
  | a :: u, v => by
    cases a <;> simp only [List.cons_append, edeg, edeg_append u v] <;> omega

lemma edeg_rep (k : ℕ) : edeg (List.replicate k Lt.e) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, edeg, ih]

section ringpart

variable {E : Type*} [Ring E]

def Bd (f : List Lt → E) : List Lt → E
  | [] => 0
  | Lt.z :: w => Bd (fun u => f (Lt.z :: u)) w
  | Lt.o :: w => Bd (fun u => f (Lt.o :: u)) w
  | Lt.e :: w => f (Lt.z :: w) - f (Lt.o :: w) - Bd (fun u => f (Lt.e :: u)) w

lemma Bd_congr : ∀ (w : List Lt) (f f' : List Lt → E),
    (∀ u, u.length = w.length → f u = f' u) → Bd f w = Bd f' w
  | [], _, _, _ => rfl
  | Lt.z :: w, f, f', h => Bd_congr w _ _ (fun u hu => h _ (by simp [hu]))
  | Lt.o :: w, f, f', h => Bd_congr w _ _ (fun u hu => h _ (by simp [hu]))
  | Lt.e :: w, f, f', h => by
    simp only [Bd]
    rw [h (Lt.z :: w) rfl, h (Lt.o :: w) rfl, Bd_congr w _ _ (fun u hu => h _ (by simp [hu]))]

lemma Bd_add : ∀ (w : List Lt) (f g : List Lt → E),
    Bd (fun u => f u + g u) w = Bd f w + Bd g w
  | [], _, _ => by simp [Bd]
  | Lt.z :: w, f, g => Bd_add w _ _
  | Lt.o :: w, f, g => Bd_add w _ _
  | Lt.e :: w, f, g => by
    simp only [Bd]; rw [Bd_add w]; abel

lemma Bd_smul : ∀ (w : List Lt) (c : ℤ) (f : List Lt → E),
    Bd (fun u => c • f u) w = c • Bd f w
  | [], _, _ => by simp [Bd]
  | Lt.z :: w, c, f => Bd_smul w c _
  | Lt.o :: w, c, f => Bd_smul w c _
  | Lt.e :: w, c, f => by
    simp only [Bd]; rw [Bd_smul w]; simp only [smul_sub]

lemma Bd_neg (w : List Lt) (f : List Lt → E) :
    Bd (fun u => - f u) w = - Bd f w := by
  have := Bd_smul w (-1) f
  simpa using this

lemma Bd_lmul : ∀ (w : List Lt) (a : E) (f : List Lt → E),
    Bd (fun u => a * f u) w = a * Bd f w
  | [], _, _ => by simp [Bd]
  | Lt.z :: w, a, f => Bd_lmul w a _
  | Lt.o :: w, a, f => Bd_lmul w a _
  | Lt.e :: w, a, f => by
    simp only [Bd]; rw [Bd_lmul w]; simp only [mul_sub]

lemma Bd_rmul : ∀ (w : List Lt) (a : E) (f : List Lt → E),
    Bd (fun u => f u * a) w = Bd f w * a
  | [], _, _ => by simp [Bd]
  | Lt.z :: w, a, f => Bd_rmul w a _
  | Lt.o :: w, a, f => Bd_rmul w a _
  | Lt.e :: w, a, f => by
    simp only [Bd]; rw [Bd_rmul w]; simp only [sub_mul]

lemma Bd_sgn : ∀ (w : List Lt) (f : List Lt → E),
    Bd (fun u => sg (edeg u) • f u) w = - (sg (edeg w) • Bd f w)
  | [], _ => by simp [Bd]
  | Lt.z :: w, f => Bd_sgn w _
  | Lt.o :: w, f => Bd_sgn w _
  | Lt.e :: w, f => by
    simp only [Bd, edeg]
    have h1 : Bd (fun u => sg (edeg u + 1) • f (Lt.e :: u)) w =
        - Bd (fun u => sg (edeg u) • f (Lt.e :: u)) w := by
      rw [← Bd_neg]; congr 1; funext u; rw [sg_succ, neg_smul]
    rw [h1, Bd_sgn w, sg_succ]
    simp only [neg_smul, neg_neg, smul_sub]
    abel

lemma Bd_ins_z : ∀ (w1 w2 : List Lt) (f : List Lt → E),
    Bd f (w1 ++ Lt.z :: w2) = Bd (fun u => f (insAt w1.length Lt.z u)) (w1 ++ w2)
  | [], _, _ => rfl
  | Lt.z :: w1, w2, f => Bd_ins_z w1 w2 _
  | Lt.o :: w1, w2, f => Bd_ins_z w1 w2 _
  | Lt.e :: w1, w2, f => by
    simp only [List.cons_append, Bd]
    rw [Bd_ins_z w1 w2]
    simp only [List.length_cons, insAt, insAt_append]

lemma Bd_ins_o : ∀ (w1 w2 : List Lt) (f : List Lt → E),
    Bd f (w1 ++ Lt.o :: w2) = Bd (fun u => f (insAt w1.length Lt.o u)) (w1 ++ w2)
  | [], _, _ => rfl
  | Lt.z :: w1, w2, f => Bd_ins_o w1 w2 _
  | Lt.o :: w1, w2, f => Bd_ins_o w1 w2 _
  | Lt.e :: w1, w2, f => by
    simp only [List.cons_append, Bd]
    rw [Bd_ins_o w1 w2]
    simp only [List.length_cons, insAt, insAt_append]

lemma Bd_prod : ∀ (w1 w2 : List Lt) (f1 f2 : List Lt → E),
    Bd (fun u => f1 (u.take w1.length) * f2 (u.drop w1.length)) (w1 ++ w2) =
      Bd f1 w1 * f2 w2 + sg (edeg w1) • (f1 w1 * Bd f2 w2)
  | [], w2, f1, f2 => by
    simp only [List.length_nil, List.take_zero, List.drop_zero, List.nil_append, Bd, zero_mul,
      edeg, sg_zero, one_smul, zero_add]
    exact Bd_lmul w2 _ f2
  | Lt.z :: w1, w2, f1, f2 => Bd_prod w1 w2 (fun u => f1 (Lt.z :: u)) f2
  | Lt.o :: w1, w2, f1, f2 => Bd_prod w1 w2 (fun u => f1 (Lt.o :: u)) f2
  | Lt.e :: w1, w2, f1, f2 => by
    simp only [List.cons_append, Bd, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
      List.take_left', List.drop_left', edeg]
    rw [Bd_prod w1 w2 (fun u => f1 (Lt.e :: u)) f2, sg_succ]
    simp only [sub_mul, neg_smul]
    abel

/-! The cube diagonal -/

def Dl (F : List Lt → List Lt → E) : List Lt → E
  | [] => F [] []
  | Lt.z :: w => Dl (fun u v => F (Lt.z :: u) (Lt.z :: v)) w
  | Lt.o :: w => Dl (fun u v => F (Lt.o :: u) (Lt.o :: v)) w
  | Lt.e :: w => Dl (fun u v => F (Lt.e :: u) (Lt.o :: v)) w +
      Dl (fun u v => sg (edeg u) • F (Lt.z :: u) (Lt.e :: v)) w

lemma Dl_add : ∀ (w : List Lt) (F F' : List Lt → List Lt → E),
    Dl (fun u v => F u v + F' u v) w = Dl F w + Dl F' w
  | [], _, _ => rfl
  | Lt.z :: w, F, F' => Dl_add w _ _
  | Lt.o :: w, F, F' => Dl_add w _ _
  | Lt.e :: w, F, F' => by
    have h1 := Dl_add w (fun u v => F (Lt.e :: u) (Lt.o :: v)) (fun u v => F' (Lt.e :: u) (Lt.o :: v))
    have h2 := Dl_add w (fun u v => sg (edeg u) • F (Lt.z :: u) (Lt.e :: v))
      (fun u v => sg (edeg u) • F' (Lt.z :: u) (Lt.e :: v))
    simp only [Dl, smul_add]
    rw [h1, h2]; abel

lemma Dl_map (φ : E →+ E) : ∀ (w : List Lt) (F : List Lt → List Lt → E),
    φ (Dl F w) = Dl (fun u v => φ (F u v)) w
  | [], _ => rfl
  | Lt.z :: w, F => Dl_map φ w _
  | Lt.o :: w, F => Dl_map φ w _
  | Lt.e :: w, F => by
    simp only [Dl, map_add]
    rw [Dl_map φ w, Dl_map φ w]
    simp only [map_zsmul]

lemma Dl_lmul (a : E) (w : List Lt) (F : List Lt → List Lt → E) :
    Dl (fun u v => a * F u v) w = a * Dl F w :=
  (Dl_map (AddMonoidHom.mulLeft a) w F).symm

lemma Dl_rmul (a : E) (w : List Lt) (F : List Lt → List Lt → E) :
    Dl (fun u v => F u v * a) w = Dl F w * a :=
  (Dl_map (AddMonoidHom.mulRight a) w F).symm

lemma Dl_smul (c : ℤ) (w : List Lt) (F : List Lt → List Lt → E) :
    Dl (fun u v => c • F u v) w = c • Dl F w :=
  (Dl_map (zsmulAddGroupHom c) w F).symm

lemma Dl_neg (w : List Lt) (F : List Lt → List Lt → E) :
    Dl (fun u v => - F u v) w = - Dl F w := by
  have := Dl_smul (-1) w F; simpa using this

lemma Dl_sub (w : List Lt) (F F' : List Lt → List Lt → E) :
    Dl (fun u v => F u v - F' u v) w = Dl F w - Dl F' w := by
  simp only [sub_eq_add_neg]; rw [Dl_add, Dl_neg]

/-- the cube diagonal is a chain map -/
lemma Bd_Dl : ∀ (w : List Lt) (F : List Lt → List Lt → E),
    Bd (Dl F) w = Dl (fun u v => Bd (fun u' => F u' v) u + sg (edeg u) • Bd (fun v' => F u v') v) w
  | [], _ => by simp [Bd, Dl, edeg, sg_zero]
  | Lt.z :: w, F => Bd_Dl w _
  | Lt.o :: w, F => Bd_Dl w _
  | Lt.e :: w, F => by
    simp only [Bd, Dl]
    rw [Bd_add, Bd_Dl w, Bd_Dl w]
    simp only [← Dl_sub, ← Dl_add]
    congr 1; funext u v
    simp only [Bd, edeg]
    rw [Bd_sgn, Bd_smul, sg_succ]
    simp only [neg_smul, smul_sub, smul_add, smul_smul, sg_mul_self, one_smul]
    abel

lemma Dl_ins_z : ∀ (w1 w2 : List Lt) (F : List Lt → List Lt → E),
    Dl F (w1 ++ Lt.z :: w2) =
      Dl (fun u v => F (insAt w1.length Lt.z u) (insAt w1.length Lt.z v)) (w1 ++ w2)
  | [], _, _ => rfl
  | Lt.z :: w1, w2, F => Dl_ins_z w1 w2 _
  | Lt.o :: w1, w2, F => Dl_ins_z w1 w2 _
  | Lt.e :: w1, w2, F => by
    simp only [List.cons_append, Dl]
    rw [Dl_ins_z w1 w2, Dl_ins_z w1 w2]
    simp only [List.length_cons, insAt, edeg_insAt_z]

lemma Dl_ins_o : ∀ (w1 w2 : List Lt) (F : List Lt → List Lt → E),
    Dl F (w1 ++ Lt.o :: w2) =
      Dl (fun u1 v1 => Dl (fun u2 v2 => sg (edeg v1 * edeg u2) •
        F (u1 ++ Lt.o :: u2) (v1 ++ Lt.o :: v2)) w2) w1
  | [], w2, F => by
    simp only [List.nil_append, Dl, edeg, zero_mul, sg_zero, one_smul]
  | Lt.z :: w1, w2, F => Dl_ins_o w1 w2 _
  | Lt.o :: w1, w2, F => Dl_ins_o w1 w2 _
  | Lt.e :: w1, w2, F => by
    simp only [List.cons_append, Dl]
    rw [Dl_ins_o w1 w2, Dl_ins_o w1 w2]
    congr 1
    congr 1; funext u1 v1
    rw [← Dl_smul]
    congr 1; funext u2 v2
    simp only [edeg, edeg_append, smul_smul, List.cons_append]
    congr 1
    rw [← sg_add, ← sg_add]
    unfold sg
    rw [show edeg u1 + (edeg v1 + 1) * edeg u2 = edeg v1 * edeg u2 + (edeg u1 + edeg u2) by ring]

end ringpart

lemma take_app_cons {α : Type*} (c : α) (t : List α) : ∀ acc : List α,
    (acc ++ c :: t).take (acc.length + 1) = acc ++ [c]
  | [] => rfl
  | a :: acc => by
    show a :: (acc ++ c :: t).take (acc.length + 1) = _
    rw [take_app_cons c t acc]; rfl

lemma drop_app_cons {α : Type*} (c : α) (t : List α) : ∀ acc : List α,
    (acc ++ c :: t).drop (acc.length + 1) = t
  | [] => rfl
  | a :: acc => drop_app_cons c t acc

section phpart

variable {E : Type*} [Ring E] {G : Type*} [Monoid G]

def Ph (X : List G → E) : List G → List G → List Lt → E
  | acc, g, [] => X (acc ++ g)
  | acc, g, a :: w => match a, g with
    | Lt.z, c :: h :: t => Ph X acc (c * h :: t) w
    | Lt.e, c :: t => Ph X (acc ++ [c]) t w
    | Lt.o, c :: t => X (acc ++ [c]) * Ph X [] t w
    | _, _ => X (acc ++ g)

def mergeL : ℕ → List G → List G
  | 0, a :: b :: t => a * b :: t
  | i + 1, a :: t => a :: mergeL i t
  | _, l => l

variable (X : List G → E)

lemma Ph_nil (acc g : List G) : Ph X acc g [] = X (acc ++ g) := rfl
lemma Ph_z (acc : List G) (c h : G) (t : List G) (w : List Lt) :
    Ph X acc (c :: h :: t) (Lt.z :: w) = Ph X acc (c * h :: t) w := rfl
lemma Ph_e (acc : List G) (c : G) (t : List G) (w : List Lt) :
    Ph X acc (c :: t) (Lt.e :: w) = Ph X (acc ++ [c]) t w := rfl
lemma Ph_o (acc : List G) (c : G) (t : List G) (w : List Lt) :
    Ph X acc (c :: t) (Lt.o :: w) = X (acc ++ [c]) * Ph X [] t w := rfl

lemma Ph_E : ∀ (k : ℕ) (acc g : List G) (w : List Lt), k ≤ g.length →
    Ph X acc g (List.replicate k Lt.e ++ w) = Ph X (acc ++ g.take k) (g.drop k) w
  | 0, acc, g, w, _ => by simp
  | k + 1, acc, [], w, h => by simp at h
  | k + 1, acc, c :: t, w, h => by
    rw [List.replicate_succ, List.cons_append, Ph_e, Ph_E k _ _ _ (by simp at h; omega)]
    simp

lemma mergeL_app (c h : G) (t : List G) : ∀ acc : List G,
    mergeL acc.length (acc ++ c :: h :: t) = acc ++ c * h :: t
  | [] => rfl
  | a :: acc => by
    show a :: mergeL acc.length (acc ++ c :: h :: t) = _
    rw [mergeL_app c h t acc]; rfl

lemma Ph_Z : ∀ (i : ℕ) (acc g : List G) (u : List Lt), u.length + 2 = g.length → i ≤ u.length →
    Ph X acc g (insAt i Lt.z u) = Ph X acc (mergeL i g) u
  | 0, acc, c :: h :: t, u, _, _ => rfl
  | 0, acc, [], u, h1, _ => by simp at h1
  | 0, acc, [_], u, h1, _ => by simp at h1
  | i + 1, acc, g, [], _, h2 => by simp at h2
  | i + 1, acc, [], b :: u, h1, _ => by simp at h1
  | i + 1, acc, a :: g, b :: u, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    cases b with
    | e =>
      show Ph X acc (a :: g) (Lt.e :: insAt i Lt.z u) = Ph X acc (a :: mergeL i g) (Lt.e :: u)
      rw [Ph_e, Ph_e, Ph_Z i _ _ _ (by omega) (by omega)]
    | o =>
      show Ph X acc (a :: g) (Lt.o :: insAt i Lt.z u) = Ph X acc (a :: mergeL i g) (Lt.o :: u)
      rw [Ph_o, Ph_o, Ph_Z i _ _ _ (by omega) (by omega)]
    | z =>
      show Ph X acc (a :: g) (Lt.z :: insAt i Lt.z u) = Ph X acc (a :: mergeL i g) (Lt.z :: u)
      match g, i with
      | [], _ => simp at h1
      | [_], _ => simp at h1 <;> omega
      | a2 :: h :: t, 0 =>
        show Ph X acc (a :: a2 :: h :: t) (Lt.z :: insAt 0 Lt.z u) =
          Ph X acc (a :: a2 * h :: t) (Lt.z :: u)
        rw [Ph_z, Ph_z, Ph_Z 0 _ _ _ (by simp at h1 ⊢; omega) (by omega)]
        show Ph X acc (a * a2 * h :: t) u = Ph X acc (a * (a2 * h) :: t) u
        rw [mul_assoc]
      | a2 :: h :: t, j + 1 =>
        show Ph X acc (a :: a2 :: h :: t) (Lt.z :: insAt (j + 1) Lt.z u) =
          Ph X acc (a :: a2 :: mergeL j (h :: t)) (Lt.z :: u)
        rw [Ph_z, Ph_z, Ph_Z (j + 1) _ _ _ (by simp at h1 ⊢; omega) (by omega)]
        rfl

lemma Ph_O : ∀ (i : ℕ) (acc g : List G) (u : List Lt), u.length + 2 = g.length → i ≤ u.length →
    Ph X acc g (insAt i Lt.o u) =
      Ph X acc (g.take (i + 1)) (u.take i) * Ph X [] (g.drop (i + 1)) (u.drop i)
  | 0, acc, c :: t, u, _, _ => rfl
  | 0, acc, [], u, h1, _ => by simp at h1
  | i + 1, acc, g, [], _, h2 => by simp at h2
  | i + 1, acc, [], b :: u, h1, _ => by simp at h1
  | i + 1, acc, a :: g, b :: u, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    cases b with
    | e =>
      show Ph X acc (a :: g) (Lt.e :: insAt i Lt.o u) =
        Ph X acc (a :: g.take (i + 1)) (Lt.e :: u.take i) * Ph X [] (g.drop (i + 1)) (u.drop i)
      rw [Ph_e, Ph_e, Ph_O i _ _ _ (by omega) (by omega)]
    | o =>
      show Ph X acc (a :: g) (Lt.o :: insAt i Lt.o u) =
        Ph X acc (a :: g.take (i + 1)) (Lt.o :: u.take i) * Ph X [] (g.drop (i + 1)) (u.drop i)
      rw [Ph_o, Ph_o, Ph_O i _ _ _ (by omega) (by omega), mul_assoc]
    | z =>
      match g with
      | [] => simp at h1
      | a2 :: g =>
        show Ph X acc (a :: a2 :: g) (Lt.z :: insAt i Lt.o u) =
          Ph X acc (a :: a2 :: g.take i) (Lt.z :: u.take i) * Ph X [] (g.drop i) (u.drop i)
        rw [Ph_z, Ph_z, Ph_O i _ _ _ (by simp at h1 ⊢; omega) (by omega)]
        rfl

lemma Ph_sigma (σ : E →+* E) (hσ : ∀ l : List G, l ≠ [] → σ (X l) = sg (l.length - 1) • X l) :
    ∀ (w : List Lt) (acc g : List G), g.length = w.length + 1 →
    σ (Ph X acc g w) = sg (acc.length + edeg w) • Ph X acc g w
  | [], acc, g, _ => by
    rw [Ph_nil, hσ _ (List.ne_nil_of_length_pos (by simp at *; omega))]
    simp only [List.length_append, edeg, add_zero]; congr 2; simp at *; omega
  | Lt.z :: w, acc, [], h => by simp at h
  | Lt.z :: w, acc, [_], h => by simp at h
  | Lt.z :: w, acc, c :: h :: t, hl => by
    rw [Ph_z, Ph_sigma σ hσ w _ _ (by simp at hl ⊢; omega)]; rfl
  | Lt.e :: w, acc, [], h => by simp at h
  | Lt.e :: w, acc, c :: t, hl => by
    rw [Ph_e, Ph_sigma σ hσ w _ _ (by simp at hl ⊢; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, edeg]; congr 2; omega
  | Lt.o :: w, acc, [], h => by simp at h
  | Lt.o :: w, acc, c :: t, hl => by
    rw [Ph_o, map_mul, Ph_sigma σ hσ w _ _ (by simp at hl ⊢; omega), hσ _ (by simp)]
    simp only [List.length_append, List.length_cons, List.length_nil, edeg, smul_mul_smul,
      ← sg_add]
    congr 2; omega

lemma Ph_comm (y : E) (dy : ℕ) (hy : ∀ l : List G, l ≠ [] → y * X l = sg (dy * (l.length - 1)) • (X l * y)) :
    ∀ (w : List Lt) (acc g : List G), g.length = w.length + 1 →
    y * Ph X acc g w = sg (dy * (acc.length + edeg w)) • (Ph X acc g w * y)
  | [], acc, g, _ => by
    rw [Ph_nil, hy _ (List.ne_nil_of_length_pos (by simp at *; omega))]
    simp only [List.length_append, edeg, add_zero]; congr 3; simp at *; omega
  | Lt.z :: w, acc, [], h => by simp at h
  | Lt.z :: w, acc, [_], h => by simp at h
  | Lt.z :: w, acc, c :: h :: t, hl => by
    rw [Ph_z, Ph_comm y dy hy w _ _ (by simp at hl ⊢; omega)]; rfl
  | Lt.e :: w, acc, [], h => by simp at h
  | Lt.e :: w, acc, c :: t, hl => by
    rw [Ph_e, Ph_comm y dy hy w _ _ (by simp at hl ⊢; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, edeg]; congr 3; omega
  | Lt.o :: w, acc, [], h => by simp at h
  | Lt.o :: w, acc, c :: t, hl => by
    rw [Ph_o, ← mul_assoc, hy _ (by simp), smul_mul_assoc, mul_assoc,
      Ph_comm y dy hy w _ _ (by simp at hl ⊢; omega), mul_smul_comm, smul_smul, ← sg_add, ← mul_assoc]
    simp only [List.length_append, List.length_cons, List.length_nil, edeg]
    congr 2; rw [← mul_add]; congr 1; omega

lemma Ph_D (σ : E →+* E) (D : E →+ E) (hD : ∀ x y : E, D (x * y) = D x * y + σ x * D y)
    (hσ : ∀ l : List G, l ≠ [] → σ (X l) = sg (l.length - 1) • X l)
    (hXD : ∀ l : List G, l ≠ [] → D (X l) = Bd (Ph X [] l) (List.replicate (l.length - 1) Lt.e)) :
    ∀ (w : List Lt) (acc g : List G), g.length = w.length + 1 →
    D (Ph X acc g w) = Bd (Ph X [] (acc ++ g)) (List.replicate acc.length Lt.e ++ w)
  | [], acc, g, hl => by
    rw [Ph_nil, hXD _ (List.ne_nil_of_length_pos (by simp at *; omega)), List.append_nil]
    congr 2; simp at hl ⊢; omega
  | Lt.z :: w, acc, [], h => by simp at h
  | Lt.z :: w, acc, [_], h => by simp at h
  | Lt.z :: w, acc, c :: h :: t, hl => by
    simp only [List.length_cons] at hl
    rw [Ph_z, Ph_D σ D hD hσ hXD w _ _ (by simp; omega), Bd_ins_z, List.length_replicate]
    apply Bd_congr
    intro u hu
    simp only [List.length_append, List.length_replicate] at hu
    rw [Ph_Z X acc.length [] (acc ++ c :: h :: t) u (by simp; omega) (by omega), mergeL_app]
  | Lt.e :: w, acc, [], h => by simp at h
  | Lt.e :: w, acc, c :: t, hl => by
    rw [Ph_e, Ph_D σ D hD hσ hXD w _ _ (by simp at hl ⊢; omega)]
    simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil,
      List.replicate_succ', List.singleton_append, List.cons_append, List.nil_append]
  | Lt.o :: w, acc, [], h => by simp at h
  | Lt.o :: w, acc, c :: t, hl => by
    simp only [List.length_cons] at hl
    rw [Ph_o, hD, Ph_D σ D hD hσ hXD w _ _ (by omega), hXD _ (by simp), hσ _ (by simp),
      Bd_ins_o, List.length_replicate]
    have hcg : ∀ u : List Lt, u.length = (List.replicate acc.length Lt.e ++ w).length →
        Ph X [] (acc ++ c :: t) (insAt acc.length Lt.o u) =
          Ph X [] (acc ++ [c]) (u.take (List.replicate acc.length Lt.e).length) *
            Ph X [] t (u.drop (List.replicate acc.length Lt.e).length) := by
      intro u hu
      simp only [List.length_append, List.length_replicate] at hu ⊢
      rw [Ph_O X acc.length [] (acc ++ c :: t) u (by simp; omega) (by omega)]
      congr 2
      · exact take_app_cons c t acc
      · exact drop_app_cons c t acc
    rw [Bd_congr _ _ _ hcg, Bd_prod, edeg_rep]
    have hE : Ph X [] (acc ++ [c]) (List.replicate acc.length Lt.e) = X (acc ++ [c]) := by
      have := Ph_E X acc.length [] (acc ++ [c]) [] (by simp)
      rw [List.append_nil] at this; rw [this]
      simp [Ph_nil]
    rw [hE]
    simp only [List.length_append, List.length_cons, List.length_nil, List.nil_append,
      List.replicate_zero, List.append_nil, add_tsub_cancel_right, smul_mul_assoc]

end phpart

lemma Dl_congr {E : Type*} [Ring E] : ∀ (w : List Lt) (F F' : List Lt → List Lt → E),
    (∀ u v, u.length = w.length → v.length = w.length → F u v = F' u v) → Dl F w = Dl F' w
  | [], _, _, h => h [] [] rfl rfl
  | Lt.z :: w, F, F', h => Dl_congr w _ _ (fun u v hu hv => h _ _ (by simp [hu]) (by simp [hv]))
  | Lt.o :: w, F, F', h => Dl_congr w _ _ (fun u v hu hv => h _ _ (by simp [hu]) (by simp [hv]))
  | Lt.e :: w, F, F', h => by
    simp only [Dl]
    rw [Dl_congr w _ _ (fun u v hu hv => h _ _ (by simp [hu]) (by simp [hv])),
      Dl_congr w (fun u v => sg (edeg u) • F (Lt.z :: u) (Lt.e :: v)) _
        (fun u v hu hv => by rw [h _ _ (by simp [hu]) (by simp [hv])])]

lemma Bd_rep_congr {E : Type*} [Ring E] : ∀ (n : ℕ) (f f' : List Lt → E),
    (∀ i m, i + m + 1 = n →
      f (List.replicate i Lt.e ++ Lt.z :: List.replicate m Lt.e) =
        f' (List.replicate i Lt.e ++ Lt.z :: List.replicate m Lt.e) ∧
      f (List.replicate i Lt.e ++ Lt.o :: List.replicate m Lt.e) =
        f' (List.replicate i Lt.e ++ Lt.o :: List.replicate m Lt.e)) →
    Bd f (List.replicate n Lt.e) = Bd f' (List.replicate n Lt.e)
  | 0, _, _, _ => rfl
  | n + 1, f, f', h => by
    rw [List.replicate_succ]
    simp only [Bd]
    have h0 := h 0 n (by omega)
    simp only [List.replicate_zero, List.nil_append] at h0
    rw [h0.1, h0.2,
      Bd_rep_congr n (fun u => f (Lt.e :: u)) (fun u => f' (Lt.e :: u))
        (fun i m him => h (i + 1) m (by omega))]

lemma length_mergeL {G : Type*} [Monoid G] : ∀ (i : ℕ) (g : List G), i + 2 ≤ g.length →
    (mergeL i g).length + 1 = g.length
  | 0, a :: b :: t, _ => rfl
  | 0, [], h => by simp at h
  | 0, [_], h => by simp at h
  | i + 1, [], h => by simp at h
  | i + 1, a :: t, h => by
    show (mergeL i t).length + 1 + 1 = t.length + 1
    rw [length_mergeL i t (by simp at h; omega)]

section hrpart

variable {E : Type*} [Ring E] {G : Type*} [Monoid G]

def Hr (X Y : List G → E) (g : List G) : E :=
  Dl (fun u v => Ph X [] g u * Ph Y [] g v) (List.replicate (g.length - 1) Lt.e)

variable (X Y : List G → E) (σ : E →+* E) (D : E →+ E)
  (hD : ∀ x y : E, D (x * y) = D x * y + σ x * D y)
  (hσX : ∀ l : List G, l ≠ [] → σ (X l) = sg (l.length - 1) • X l)
  (hσY : ∀ l : List G, l ≠ [] → σ (Y l) = sg (l.length - 1) • Y l)
  (hXD : ∀ l : List G, l ≠ [] → D (X l) = Bd (Ph X [] l) (List.replicate (l.length - 1) Lt.e))
  (hYD : ∀ l : List G, l ≠ [] → D (Y l) = Bd (Ph Y [] l) (List.replicate (l.length - 1) Lt.e))
  (hcomm : ∀ l l' : List G, l ≠ [] → l' ≠ [] →
    Y l' * X l = sg ((l'.length - 1) * (l.length - 1)) • (X l * Y l'))

lemma Hr_eq (g : List G) (n : ℕ) (h : g.length = n + 1) :
    Hr X Y g = Dl (fun u v => Ph X [] g u * Ph Y [] g v) (List.replicate n Lt.e) := by
  unfold Hr; rw [h]; rfl

lemma Ph_rep (Z : List G → E) (g : List G) (n : ℕ) (h : g.length = n + 1) :
    Ph Z [] g (List.replicate n Lt.e) = Z g := by
  have := Ph_E Z n [] g [] (by omega)
  rw [List.append_nil] at this
  rw [this, Ph_nil, List.nil_append, List.take_append_drop]

include hcomm in
lemma comm_PhY_X (l : List G) (hl : l ≠ []) (v : List Lt) (g : List G) (hg : g.length = v.length + 1) :
    Ph Y [] g v * X l = sg (edeg v * (l.length - 1)) • (X l * Ph Y [] g v) := by
  have key := Ph_comm Y (X l) (l.length - 1) (fun l' hl' => by
    rw [hcomm l l' hl hl', smul_smul, ← sg_add, sg_comm_sq, one_smul]) v [] g hg
  simp only [List.length_nil, zero_add] at key
  rw [key, smul_smul, ← sg_add, sg_comm_sq, one_smul]

include hcomm in
lemma comm_PhY_PhX (u v : List Lt) (g g' : List G) (hg : g.length = v.length + 1)
    (hg' : g'.length = u.length + 1) :
    Ph Y [] g v * Ph X [] g' u = sg (edeg v * edeg u) • (Ph X [] g' u * Ph Y [] g v) := by
  have := Ph_comm X (Ph Y [] g v) (edeg v) (fun l hl => comm_PhY_X X Y hcomm l hl v g hg) u [] g' hg'
  simpa using this

include hD hσX hσY hXD hYD hcomm in
theorem Hr_D (g : List G) (n : ℕ) (hg : g.length = n + 1) :
    D (Hr X Y g) = Bd (Ph (Hr X Y) [] g) (List.replicate n Lt.e) := by
  rw [Hr_eq X Y g n hg, Dl_map]
  have step1 : Dl (fun u v => D (Ph X [] g u * Ph Y [] g v)) (List.replicate n Lt.e) =
      Dl (fun u v => Bd (fun u' => Ph X [] g u' * Ph Y [] g v) u +
        sg (edeg u) • Bd (fun v' => Ph X [] g u * Ph Y [] g v') v) (List.replicate n Lt.e) := by
    apply Dl_congr
    intro u v hu hv
    simp only [List.length_replicate] at hu hv
    rw [hD, Ph_D X σ D hD hσX hXD u [] g (by omega), Ph_D Y σ D hD hσY hYD v [] g (by omega),
      Ph_sigma X σ hσX u [] g (by omega), Bd_rmul, Bd_lmul]
    simp only [List.nil_append, List.replicate_zero, List.length_nil, zero_add, smul_mul_assoc]
  rw [step1, ← Bd_Dl]
  apply Bd_rep_congr
  intro i m him
  have hins : ∀ a : Lt, List.replicate i Lt.e ++ a :: List.replicate m Lt.e =
      insAt i a (List.replicate (i + m) Lt.e) := by
    intro a
    have := insAt_append a (List.replicate i Lt.e) (List.replicate m Lt.e)
    rw [List.length_replicate] at this
    rw [List.replicate_add, this]
  have hinsu : ∀ (a : Lt) (u1 u2 : List Lt), u1 ++ a :: u2 = insAt u1.length a (u1 ++ u2) :=
    fun a u1 u2 => (insAt_append a u1 u2).symm
  constructor
  · have hmL := length_mergeL i g (by omega)
    rw [Dl_ins_z, List.length_replicate, ← List.replicate_add, hins,
      Ph_Z (Hr X Y) i [] g (List.replicate (i + m) Lt.e) (by simp; omega) (by simp),
      Ph_rep _ _ (i + m) (by omega), Hr_eq X Y _ (i + m) (by omega)]
    apply Dl_congr
    intro u v hu hv
    simp only [List.length_replicate] at hu hv
    rw [Ph_Z X i [] g u (by omega) (by omega), Ph_Z Y i [] g v (by omega) (by omega)]
  · rw [Dl_ins_o, hins, Ph_O (Hr X Y) i [] g (List.replicate (i + m) Lt.e) (by simp; omega) (by simp),
      List.take_replicate, List.drop_replicate, min_eq_left (by omega), Nat.add_sub_cancel_left]
    have hl1 : (g.take (i + 1)).length = i + 1 := by simp; omega
    have hl2 : (g.drop (i + 1)).length = m + 1 := by simp; omega
    rw [Ph_rep _ _ i hl1, Ph_rep _ _ m hl2, Hr_eq X Y _ i hl1, Hr_eq X Y _ m hl2, ← Dl_rmul]
    apply Dl_congr
    intro u1 v1 hu1 hv1
    simp only [List.length_replicate] at hu1 hv1
    rw [← Dl_lmul]
    apply Dl_congr
    intro u2 v2 hu2 hv2
    simp only [List.length_replicate] at hu2 hv2
    rw [hinsu Lt.o u1 u2, hinsu Lt.o v1 v2,
      Ph_O X u1.length [] g (u1 ++ u2) (by simp; omega) (by simp),
      Ph_O Y v1.length [] g (v1 ++ v2) (by simp; omega) (by simp),
      List.take_left' rfl, List.drop_left' rfl, List.take_left' rfl, List.drop_left' rfl, hu1, hv1]
    have hc := comm_PhY_PhX X Y hcomm u2 v1 (g.take (i + 1)) (g.drop (i + 1)) (by omega) (by omega)
    rw [mul_assoc, ← mul_assoc (Ph X [] (g.drop (i + 1)) u2)]
    have hc' : Ph X [] (g.drop (i + 1)) u2 * Ph Y [] (g.take (i + 1)) v1 =
        sg (edeg v1 * edeg u2) • (Ph Y [] (g.take (i + 1)) v1 * Ph X [] (g.drop (i + 1)) u2) := by
      rw [hc, smul_smul, sg_mul_self, one_smul]
    rw [hc', smul_mul_assoc, mul_smul_comm, smul_smul, sg_mul_self, one_smul]
    simp only [mul_assoc]

end hrpart

end OMAh390

namespace OMAh390
open OMA.S_mo_390211

lemma signPow_eq (n : ℕ) : signPow n = sg n := by
  unfold signPow sg
  rcases Nat.even_or_odd n with h | h
  · rw [if_pos (Nat.even_iff.mp h), h.neg_one_pow]
  · rw [if_neg (by have := Nat.odd_iff.mp h; omega), h.neg_one_pow]

section gen
variable {k : Type} [CommRing k] (C : NonNegChainComplex k)

abbrev Vt := ∀ m : ℕ, C.obj m
abbrev EC := Module.End k (Vt C)

lemma castObj_self {a : ℕ} (h : a = a) (v : C.obj a) : castObj C h v = v := rfl

lemma castObj_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (v : C.obj a) :
    castObj C h2 (castObj C h1 v) = castObj C (h1.trans h2) v := by
  subst h1; subst h2; rfl

lemma castObj_dep {r : ℕ} (f : EndMap C r) (x : Vt C) {a b j : ℕ} (hab : a = b)
    (h1 : a + r = j) (h2 : b + r = j) :
    castObj C h1 (f a (x a)) = castObj C h2 (f b (x b)) := by
  subst hab; rfl

def iotaF {r : ℕ} (f : EndMap C r) (x : Vt C) (j : ℕ) : C.obj j :=
  if h : r ≤ j then castObj C (Nat.sub_add_cancel h) (f (j - r) (x (j - r))) else 0

def iota {r : ℕ} (f : EndMap C r) : EC C where
  toFun x j := iotaF C f x j
  map_add' x y := by
    funext j; simp only [iotaF, Pi.add_apply]; split_ifs <;> simp [map_add]
  map_smul' c x := by
    funext j; simp only [iotaF, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [map_smul]

lemma iota_apply_eq {r : ℕ} (f : EndMap C r) (x : Vt C) (m j : ℕ) (h : m + r = j) :
    iota C f x j = castObj C h (f m (x m)) := by
  show iotaF C f x j = _
  unfold iotaF
  rw [dif_pos (by omega)]
  exact castObj_dep C f x (by omega) _ _

lemma iota_apply_lt {r : ℕ} (f : EndMap C r) (x : Vt C) (j : ℕ) (h : j < r) :
    iota C f x j = 0 := by
  show iotaF C f x j = _
  unfold iotaF
  rw [dif_neg (by omega)]

lemma iota_apply_add {r : ℕ} (f : EndMap C r) (x : Vt C) (m : ℕ) :
    iota C f x (m + r) = f m (x m) := iota_apply_eq C f x m _ rfl

lemma ext_deg (r : ℕ) (F G : EC C) (hlt : ∀ x j, j < r → F x j = G x j)
    (hge : ∀ x m, F x (m + r) = G x (m + r)) : F = G := by
  apply LinearMap.ext; intro x; funext j
  by_cases h : j < r
  · exact hlt x j h
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + r := ⟨j - r, by omega⟩
    exact hge x m

lemma iota_comp {r s : ℕ} (f : EndMap C r) (g : EndMap C s) :
    iota C (compEnd f g) = iota C f * iota C g := by
  apply ext_deg C (r + s)
  · intro x j hj
    rw [iota_apply_lt C _ x j hj, Module.End.mul_apply]
    by_cases h : j < r
    · rw [iota_apply_lt C _ _ j h]
    · rw [iota_apply_eq C f _ (j - r) j (by omega), iota_apply_lt C g x (j - r) (by omega), map_zero,
        map_zero]
  · intro x m
    rw [iota_apply_add, Module.End.mul_apply, iota_apply_eq C f _ (m + s) _ (by omega),
      iota_apply_add]
    simp only [compEnd, LinearMap.comp_apply, LinearEquiv.coe_coe]

/-- the additive version -/
def iotaH (r : ℕ) : (∀ m : ℕ, C.obj m →ₗ[k] C.obj (m + r)) →+ EC C where
  toFun f := iota C (r := r) f
  map_zero' := by
    apply LinearMap.ext; intro x; funext j
    show iotaF C _ x j = 0
    unfold iotaF; split_ifs
    · simp only [Pi.zero_apply, LinearMap.zero_apply, map_zero]
    · rfl
  map_add' f g := by
    apply LinearMap.ext; intro x; funext j
    show iotaF C _ x j = iotaF C _ x j + iotaF C _ x j
    unfold iotaF; split_ifs
    · simp only [Pi.add_apply, LinearMap.add_apply, map_add]
    · simp

lemma iota_zero (r : ℕ) : iota C (zeroEnd C r) = 0 := (iotaH C r).map_zero

lemma iota_add {r : ℕ} (f g : EndMap C r) : iota C (addEnd f g) = iota C f + iota C g :=
  (iotaH C r).map_add f g

lemma iota_neg {r : ℕ} (f : EndMap C r) : iota C (negEnd f) = - iota C f :=
  (iotaH C r).map_neg f

lemma iota_sub {r : ℕ} (f g : EndMap C r) : iota C (subEnd f g) = iota C f - iota C g := by
  unfold subEnd; rw [iota_add, iota_neg, sub_eq_add_neg]

lemma iota_zsmul {r : ℕ} (c : ℤ) (f : EndMap C r) : iota C (zsmulEnd c f) = c • iota C f :=
  map_zsmul (iotaH C r) c (show ∀ m : ℕ, C.obj m →ₗ[k] C.obj (m + r) from f)

lemma iota_cast {r₁ r₂ : ℕ} (h : r₁ = r₂) (f : EndMap C r₁) : iota C (castEnd h f) = iota C f := by
  subst h; rfl

lemma iota_sumFin {r : ℕ} : ∀ (n : ℕ) (F : Fin n → EndMap C r),
    iota C (sumFinEnd n F) = ∑ i, iota C (F i)
  | 0, F => by
    show iota C (zeroEnd C r) = _
    rw [iota_zero, Fin.sum_univ_zero]
  | n + 1, F => by
    rw [sumFinEnd, iota_add, iota_sumFin n, Fin.sum_univ_succ]

lemma iota_id : iota C (idEnd C) = 1 := by
  apply LinearMap.ext; intro x; funext j
  rw [iota_apply_eq C _ x j j rfl]; rfl

lemma iota_inj {r : ℕ} (f g : EndMap C r) (h : iota C f = iota C g) : f = g := by
  funext m; apply LinearMap.ext; intro x
  have := congrFun (LinearMap.congr_fun h (Pi.single m x)) (m + r)
  rw [iota_apply_add, iota_apply_add, Pi.single_eq_same] at this
  exact this

def piE (n : ℕ) (F : EC C) : EndMap C n :=
  fun m => (LinearMap.proj (m + n)) ∘ₗ F ∘ₗ (LinearMap.single k (fun j => C.obj j) m)

lemma piE_iota {n : ℕ} (f : EndMap C n) : piE C n (iota C f) = f := by
  funext m; apply LinearMap.ext; intro x
  simp only [piE, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
  rw [iota_apply_add, Pi.single_eq_same]

/-! grading operator, differential -/

def Pm : EC C where
  toFun x j := (sg j : ℤ) • x j
  map_add' x y := by funext j; simp [smul_add]
  map_smul' c x := by
    funext j
    show (sg j : ℤ) • (c • x j) = c • ((sg j : ℤ) • x j)
    rw [smul_comm]

lemma Pm_sq : Pm C * Pm C = 1 := by
  apply LinearMap.ext; intro x; funext j
  show (sg j : ℤ) • ((sg j : ℤ) • x j) = x j
  rw [smul_smul, sg_mul_self, one_smul]

def sig : EC C →+* EC C where
  toFun F := Pm C * F * Pm C
  map_one' := by rw [mul_one, Pm_sq]
  map_mul' F G := by
    show Pm C * (F * G) * Pm C = Pm C * F * Pm C * (Pm C * G * Pm C)
    have := Pm_sq C
    calc Pm C * (F * G) * Pm C = Pm C * F * (Pm C * Pm C) * G * Pm C := by
          rw [this]; simp only [mul_one, mul_assoc]
      _ = _ := by simp only [mul_assoc]
  map_zero' := by simp
  map_add' F G := by simp [mul_add, add_mul]

def dC : EC C where
  toFun x j := C.d j (x (j + 1))
  map_add' x y := by funext j; simp
  map_smul' c x := by funext j; simp

def Dm : EC C →+ EC C where
  toFun F := dC C * F - sig C F * dC C
  map_zero' := by simp
  map_add' F G := by simp only [map_add, mul_add, add_mul]; abel

lemma Dm_apply (F : EC C) : Dm C F = dC C * F - sig C F * dC C := rfl

lemma Dm_mul (x y : EC C) : Dm C (x * y) = Dm C x * y + sig C x * Dm C y := by
  simp only [Dm_apply, map_mul, mul_sub, sub_mul, mul_assoc]; abel

lemma sig_iota {r : ℕ} (f : EndMap C r) : sig C (iota C f) = (sg r : ℤ) • iota C f := by
  apply ext_deg C r
  · intro x j hj
    show (sg j : ℤ) • iota C f (Pm C x) j = (sg r : ℤ) • iota C f x j
    rw [iota_apply_lt C _ _ j hj, iota_apply_lt C _ _ j hj, smul_zero, smul_zero]
  · intro x m
    show (sg (m + r) : ℤ) • iota C f (Pm C x) (m + r) = (sg r : ℤ) • iota C f x (m + r)
    rw [iota_apply_add, iota_apply_add]
    show (sg (m + r) : ℤ) • f m ((sg m : ℤ) • x m) = _
    rw [map_zsmul, smul_smul, sg_add, mul_comm (sg m), mul_assoc, sg_mul_self, mul_one]

lemma castObj_d {a b c : ℕ} (h : a = b) (h' : c = a + 1) (h'' : c = b + 1) (v : C.obj c) :
    castObj C h (C.d a (castObj C h' v)) = C.d b (castObj C h'' v) := by
  subst h; subst h'; rfl

lemma Dm_iota {r : ℕ} (f : EndMap C (r + 1)) : Dm C (iota C f) = iota C (diffEnd f) := by
  rw [Dm_apply, sig_iota]
  apply ext_deg C r
  · intro x j hj
    rw [iota_apply_lt C _ x j hj]
    show C.d j (iota C f x (j + 1)) - ((sg (r + 1) : ℤ) • iota C f) (dC C x) j = 0
    rw [iota_apply_lt C _ _ _ (by omega), LinearMap.smul_apply, Pi.smul_apply,
      iota_apply_lt C _ _ _ (by omega)]
    simp
  · intro x m
    rw [iota_apply_add]
    show C.d (m + r) (iota C f x (m + r + 1)) - ((sg (r + 1) : ℤ) • iota C f) (dC C x) (m + r) = _
    rw [iota_apply_eq C f x m (m + r + 1) (by omega), LinearMap.smul_apply, Pi.smul_apply]
    rcases m with _ | m
    · rw [iota_apply_lt C _ _ _ (by omega), smul_zero, sub_zero]
      show _ = castObj C (Nat.zero_add r).symm (C.d r (castObj C (Nat.zero_add (r + 1)) (f 0 (x 0))))
      rw [castObj_d C (Nat.zero_add r).symm (Nat.zero_add (r + 1)) rfl]
    · rw [iota_apply_eq C f _ m (m + 1 + r) (by omega)]
      show _ = C.d (m + 1 + r) (f (m + 1) (x (m + 1))) - signPow (r + 1) •
        castObj C (by omega : m + (r + 1) = m + 1 + r) (f m (C.d m (x (m + 1))))
      rw [signPow_eq]
      rfl

lemma Dm_iota_chain (f : EndMap C 0) (hf : IsChainMap f) : Dm C (iota C f) = 0 := by
  rw [Dm_apply, sig_iota]
  apply LinearMap.ext; intro x; funext j
  show C.d j (iota C f x (j + 1)) - ((sg 0 : ℤ) • iota C f) (dC C x) j = 0
  rw [LinearMap.smul_apply, Pi.smul_apply, iota_apply_eq C f x (j + 1) (j + 1) rfl, iota_apply_eq C f _ j j rfl]
  show C.d j (f (j + 1) (x (j + 1))) - (sg 0 : ℤ) • f j (C.d j (x (j + 1))) = 0
  rw [hf, sg_zero, one_smul, sub_self]

lemma chain_of_Dm (f : EndMap C 0) (h : Dm C (iota C f) = 0) : IsChainMap f := by
  intro m x
  have := congrFun (LinearMap.congr_fun h (Pi.single (m + 1) x)) m
  rw [Dm_apply, sig_iota] at this
  change C.d m (iota C f _ (m + 1)) - ((sg 0 : ℤ) • iota C f) (dC C _) m = 0 at this
  rw [LinearMap.smul_apply, Pi.smul_apply, iota_apply_eq C f _ (m + 1) (m + 1) rfl, iota_apply_eq C f _ m m rfl,
    sg_zero, one_smul, sub_eq_zero] at this
  change C.d m (f (m + 1) (Pi.single (m + 1) x (m + 1))) =
    f m (C.d m (Pi.single (m + 1) x (m + 1))) at this
  rw [Pi.single_eq_same] at this
  exact this

end gen

end OMAh390

namespace OMAh390
open OMA.S_mo_390211
open scoped TensorProduct

section tens
variable {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k)

abbrev Wt := ∀ p q : ℕ, C₁.obj p ⊗[k] C₂.obj q
abbrev EW := Module.End k (Wt C₁ C₂)

abbrev TC := tensorComplex C₁ C₂

lemma map_w1 {N₁ N₂ : Type} [AddCommGroup N₁] [Module k N₁] [AddCommGroup N₂] [Module k N₂]
    (w : Wt C₁ C₂) (q : ℕ) {a c : ℕ} (ha : a = c) (L : C₁.obj a →ₗ[k] N₁) (L' : C₁.obj c →ₗ[k] N₁)
    (hL : ∀ v, L v = L' (castObj C₁ ha v)) (M : C₂.obj q →ₗ[k] N₂) :
    TensorProduct.map L M (w a q) = TensorProduct.map L' M (w c q) := by
  subst ha
  have : L = L' := LinearMap.ext hL
  rw [this]

lemma map_w2 {N₁ N₂ : Type} [AddCommGroup N₁] [Module k N₁] [AddCommGroup N₂] [Module k N₂]
    (w : Wt C₁ C₂) (p : ℕ) {b c : ℕ} (hb : b = c) (M : C₁.obj p →ₗ[k] N₁)
    (L : C₂.obj b →ₗ[k] N₂) (L' : C₂.obj c →ₗ[k] N₂)
    (hL : ∀ v, L v = L' (castObj C₂ hb v)) :
    TensorProduct.map M L (w p b) = TensorProduct.map M L' (w p c) := by
  subst hb
  have : L = L' := LinearMap.ext hL
  rw [this]

lemma castObj_dep' {r : ℕ} (C : NonNegChainComplex k) (g : EndMap C r) {a b j : ℕ} (hab : a = b)
    (v : C.obj a) (h1 : a + r = j) (h2 : b + r = j) :
    castObj C h1 (g a v) = castObj C h2 (g b (castObj C hab v)) := by
  subst hab; rfl

def Psi : Wt C₁ C₂ →ₗ[k] Vt (TC C₁ C₂) where
  toFun w m i := w i.1 (m - i.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Phi : Vt (TC C₁ C₂) →ₗ[k] Wt C₁ C₂ where
  toFun x p q := TensorProduct.map LinearMap.id
    (castObj C₂ (Nat.add_sub_cancel_left (n := p) (m := q))).toLinearMap
    ((x (p + q) : TensorObj C₁ C₂ (p + q)) ⟨p, by omega⟩)
  map_add' x y := by funext p q; exact map_add _ _ _
  map_smul' c x := by funext p q; exact LinearMap.map_smul _ _ _

lemma Psi_apply (w : Wt C₁ C₂) (m : ℕ) (i : Fin (m + 1)) :
    (Psi C₁ C₂ w m : TensorObj C₁ C₂ m) i = w i.1 (m - i.1) := rfl

lemma Phi_apply (x : Vt (TC C₁ C₂)) (p q : ℕ) :
    Phi C₁ C₂ x p q = TensorProduct.map LinearMap.id
    (castObj C₂ (Nat.add_sub_cancel_left (n := p) (m := q))).toLinearMap
    ((x (p + q) : TensorObj C₁ C₂ (p + q)) ⟨p, by omega⟩) := rfl

lemma mapc_self {p a : ℕ} (h : a = a) (z : C₁.obj p ⊗[k] C₂.obj a) :
    TensorProduct.map LinearMap.id (castObj C₂ h).toLinearMap z = z := by
  have : (castObj C₂ h).toLinearMap = LinearMap.id := LinearMap.ext fun _ => rfl
  rw [this, TensorProduct.map_id]; rfl

lemma Phi_Psi (w : Wt C₁ C₂) : Phi C₁ C₂ (Psi C₁ C₂ w) = w := by
  funext p q
  rw [Phi_apply]
  show TensorProduct.map LinearMap.id _ (w p (p + q - p)) = w p q
  rw [map_w2 C₁ C₂ w p (Nat.add_sub_cancel_left (n := p) (m := q)) LinearMap.id _ LinearMap.id
    (fun v => rfl), TensorProduct.map_id]; rfl

lemma Psi_Phi (x : Vt (TC C₁ C₂)) : Psi C₁ C₂ (Phi C₁ C₂ x) = x := by
  funext m i
  rw [Psi_apply, Phi_apply]
  have key : ∀ (m' : ℕ) (hm : m' = m) (hi : i.1 < m' + 1) (hc : m' - i.1 = m - i.1),
      TensorProduct.map LinearMap.id (castObj C₂ hc).toLinearMap
        ((x m' : TensorObj C₁ C₂ m') ⟨i.1, hi⟩) = (x m : TensorObj C₁ C₂ m) i := by
    intro m' hm hi hc; subst hm; rw [mapc_self]
  exact key _ (by omega) _ _

def cj : EC (TC C₁ C₂) →+* EW C₁ C₂ where
  toFun F := Phi C₁ C₂ ∘ₗ F ∘ₗ Psi C₁ C₂
  map_one' := by
    apply LinearMap.ext; intro w
    exact Phi_Psi C₁ C₂ w
  map_mul' F G := by
    apply LinearMap.ext; intro w
    show Phi C₁ C₂ (F (G (Psi C₁ C₂ w))) = Phi C₁ C₂ (F (Psi C₁ C₂ (Phi C₁ C₂ (G (Psi C₁ C₂ w)))))
    rw [Psi_Phi]
  map_zero' := by apply LinearMap.ext; intro w; simp
  map_add' F G := by apply LinearMap.ext; intro w; simp

lemma cj_apply (F : EC (TC C₁ C₂)) (w : Wt C₁ C₂) : cj C₁ C₂ F w = Phi C₁ C₂ (F (Psi C₁ C₂ w)) := rfl

lemma cj_inj (F G : EC (TC C₁ C₂)) (h : cj C₁ C₂ F = cj C₁ C₂ G) : F = G := by
  apply LinearMap.ext; intro x
  have := LinearMap.congr_fun h (Phi C₁ C₂ x)
  rw [cj_apply, cj_apply, Psi_Phi] at this
  have h2 := congrArg (Psi C₁ C₂) this
  rwa [Psi_Phi, Psi_Phi] at h2

/-! operators on W -/

def Lift1F {r : ℕ} (f : EndMap C₁ r) (w : Wt C₁ C₂) (p q : ℕ) : C₁.obj p ⊗[k] C₂.obj q :=
  if h : r ≤ p then TensorProduct.map ((castObj C₁ (Nat.sub_add_cancel h)).toLinearMap ∘ₗ f (p - r))
    LinearMap.id (w (p - r) q) else 0

def Lift1 {r : ℕ} (f : EndMap C₁ r) : EW C₁ C₂ where
  toFun w p q := Lift1F C₁ C₂ f w p q
  map_add' x y := by
    funext p q; simp only [Lift1F, Pi.add_apply]; split_ifs <;> simp [map_add]
  map_smul' c x := by
    funext p q; simp only [Lift1F, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [map_smul]

lemma Lift1_eq {r : ℕ} (f : EndMap C₁ r) (w : Wt C₁ C₂) (a p q : ℕ) (h : a + r = p) :
    Lift1 C₁ C₂ f w p q = TensorProduct.map ((castObj C₁ h).toLinearMap ∘ₗ f a) LinearMap.id (w a q) := by
  show Lift1F C₁ C₂ f w p q = _
  unfold Lift1F
  rw [dif_pos (by omega)]
  exact map_w1 C₁ C₂ w q (by omega) _ _ (fun v => castObj_dep' C₁ f (by omega) v _ _) _

lemma Lift1_lt {r : ℕ} (f : EndMap C₁ r) (w : Wt C₁ C₂) (p q : ℕ) (h : p < r) :
    Lift1 C₁ C₂ f w p q = 0 := by
  show Lift1F C₁ C₂ f w p q = _
  unfold Lift1F
  rw [dif_neg (by omega)]

def Lift2F {s : ℕ} (g : EndMap C₂ s) (w : Wt C₁ C₂) (p q : ℕ) : C₁.obj p ⊗[k] C₂.obj q :=
  if h : s ≤ q then (sg (s * p) : ℤ) • TensorProduct.map LinearMap.id
    ((castObj C₂ (Nat.sub_add_cancel h)).toLinearMap ∘ₗ g (q - s)) (w p (q - s)) else 0

def Lift2 {s : ℕ} (g : EndMap C₂ s) : EW C₁ C₂ where
  toFun w p q := Lift2F C₁ C₂ g w p q
  map_add' x y := by
    funext p q; simp only [Lift2F, Pi.add_apply]; split_ifs <;> simp [map_add, smul_add]
  map_smul' c x := by
    funext p q; simp only [Lift2F, Pi.smul_apply, RingHom.id_apply]; split_ifs
    · rw [map_smul, smul_comm]
    · simp

lemma Lift2_eq {s : ℕ} (g : EndMap C₂ s) (w : Wt C₁ C₂) (b p q : ℕ) (h : b + s = q) :
    Lift2 C₁ C₂ g w p q = (sg (s * p) : ℤ) •
      TensorProduct.map LinearMap.id ((castObj C₂ h).toLinearMap ∘ₗ g b) (w p b) := by
  show Lift2F C₁ C₂ g w p q = _
  unfold Lift2F
  rw [dif_pos (by omega)]
  congr 1
  exact map_w2 C₁ C₂ w p (by omega) _ _ _ (fun v => castObj_dep' C₂ g (by omega) v _ _)

lemma Lift2_lt {s : ℕ} (g : EndMap C₂ s) (w : Wt C₁ C₂) (p q : ℕ) (h : q < s) :
    Lift2 C₁ C₂ g w p q = 0 := by
  show Lift2F C₁ C₂ g w p q = _
  unfold Lift2F
  rw [dif_neg (by omega)]

def dW : EW C₁ C₂ where
  toFun w p q := TensorProduct.map (C₁.d p) LinearMap.id (w (p + 1) q) +
    (sg p : ℤ) • TensorProduct.map LinearMap.id (C₂.d q) (w p (q + 1))
  map_add' x y := by funext p q; simp only [Pi.add_apply, map_add, smul_add]; abel
  map_smul' c x := by
    funext p q; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add]
    rw [smul_comm]

lemma dW_apply (w : Wt C₁ C₂) (p q : ℕ) : dW C₁ C₂ w p q =
    TensorProduct.map (C₁.d p) LinearMap.id (w (p + 1) q) +
    (sg p : ℤ) • TensorProduct.map LinearMap.id (C₂.d q) (w p (q + 1)) := rfl

lemma tensorDiff_apply' (m : ℕ) (y : TensorObj C₁ C₂ (m + 1)) (j : Fin (m + 1)) :
    tensorDiff C₁ C₂ m y j =
      TensorProduct.map (C₁.d j.1) (castObj C₂ (by omega : m + 1 - (j.1 + 1) = m - j.1)).toLinearMap (y j.succ) +
      signPow j.1 • TensorProduct.map (LinearMap.id : C₁.obj j.1 →ₗ[k] C₁.obj j.1)
        ((C₂.d (m - j.1)).comp (castObj C₂ (by omega : m + 1 - j.1 = m - j.1 + 1)).toLinearMap) (y j.castSucc) :=
  rfl

lemma cj_dC : cj C₁ C₂ (dC (TC C₁ C₂)) = dW C₁ C₂ := by
  apply LinearMap.ext; intro w; funext p q
  rw [cj_apply, Phi_apply, dW_apply]
  change TensorProduct.map LinearMap.id _
    (TensorProduct.map (C₁.d p) (castObj C₂ (by omega : p + q + 1 - (p + 1) = p + q - p)).toLinearMap
      (w (p + 1) (p + q + 1 - (p + 1))) +
    signPow p • TensorProduct.map (LinearMap.id : C₁.obj p →ₗ[k] C₁.obj p)
      ((C₂.d (p + q - p)).comp (castObj C₂ (by omega : p + q + 1 - p = p + q - p + 1)).toLinearMap)
      (w p (p + q + 1 - p))) = _
  rw [map_add, map_zsmul, signPow_eq]
  congr 1
  · change TensorProduct.map LinearMap.id _ (TensorProduct.map (C₁.d p) _ (w (p + 1) (p + q + 1 - (p + 1)))) = _
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
    exact map_w2 C₁ C₂ w (p + 1) (by omega) _ _ _ (fun v => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply, castObj_trans])
  · congr 1
    change TensorProduct.map LinearMap.id _ (TensorProduct.map LinearMap.id _ (w p (p + q + 1 - p))) = _
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
    exact map_w2 C₁ C₂ w p (by omega) _ _ _ (fun v => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact castObj_d C₂ _ _ _ v)

def PW : EW C₁ C₂ where
  toFun w p q := (sg (p + q) : ℤ) • w p q
  map_add' x y := by funext p q; simp [smul_add]
  map_smul' c x := by
    funext p q
    show (sg (p + q) : ℤ) • (c • x p q) = c • ((sg (p + q) : ℤ) • x p q)
    rw [smul_comm]

lemma cj_Pm : cj C₁ C₂ (Pm (TC C₁ C₂)) = PW C₁ C₂ := by
  apply LinearMap.ext; intro w; funext p q
  rw [cj_apply, Phi_apply]
  change TensorProduct.map LinearMap.id _ ((sg (p + q) : ℤ) • w p (p + q - p)) = (sg (p + q) : ℤ) • w p q
  rw [map_zsmul]
  congr 1
  rw [map_w2 C₁ C₂ w p (by omega) _ _ LinearMap.id (fun v => rfl), TensorProduct.map_id]; rfl

end tens

end OMAh390

namespace OMAh390
open OMA.S_mo_390211
open scoped TensorProduct

lemma sg_congr {a b : ℕ} (h : a % 2 = b % 2) : sg a = sg b := by
  have ha : sg a = sg (a % 2) := by
    unfold sg; conv_lhs => rw [← Nat.mod_add_div a 2]
    rw [pow_add, pow_mul]; norm_num
  have hb : sg b = sg (b % 2) := by
    unfold sg; conv_lhs => rw [← Nat.mod_add_div b 2]
    rw [pow_add, pow_mul]; norm_num
  rw [ha, hb, h]

section tens2
variable {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k)


def compT (m i : ℕ) (hi : i < m + 1) : (TC C₁ C₂).obj m →ₗ[k] C₁.obj i ⊗[k] C₂.obj (m - i) :=
  LinearMap.proj (R := k) (φ := fun j : Fin (m + 1) => C₁.obj j.1 ⊗[k] C₂.obj (m - j.1)) ⟨i, hi⟩

lemma TEM_def {r s : ℕ} (f : EndMap C₁ r) (g : EndMap C₂ s) (m : ℕ) (x : (TC C₁ C₂).obj m)
    (j : ℕ) (hj0 : j < m + (r + s) + 1) :
    compT C₁ C₂ _ j hj0 (tensorEndMap f g m x) = if h : r ≤ j ∧ j ≤ m + r then
      signPow (s * (j - r)) • TensorProduct.map
        ((castObj C₁ (by omega : j - r + r = j)).toLinearMap ∘ₗ f (j - r))
        ((castObj C₂ (by omega : m - (j - r) + s = m + (r + s) - j)).toLinearMap ∘ₗ g (m - (j - r)))
        (compT C₁ C₂ m (j - r) (by omega) x) else 0 := rfl

lemma TEM_apply_eq {r s : ℕ} (f : EndMap C₁ r) (g : EndMap C₂ s) (m : ℕ) (x : (TC C₁ C₂).obj m)
    (j : ℕ) (hj0 : j < m + (r + s) + 1) (a : ℕ) (hj : j = a + r) (ha : a ≤ m) :
    compT C₁ C₂ _ j hj0 (tensorEndMap f g m x) = signPow (s * a) • TensorProduct.map
      ((castObj C₁ hj.symm).toLinearMap ∘ₗ f a)
      ((castObj C₂ (by omega : m - a + s = m + (r + s) - j)).toLinearMap ∘ₗ g (m - a))
        (compT C₁ C₂ m a (by omega) x) := by
  subst hj
  rw [TEM_def, dif_pos ⟨by omega, by omega⟩]
  have key : ∀ (i : ℕ) (hi : i = a) (h0 : i < m + 1) (h1 : i + r = a + r)
      (h2 : m - i + s = m + (r + s) - (a + r)),
      signPow (s * i) • TensorProduct.map ((castObj C₁ h1).toLinearMap ∘ₗ f i)
        ((castObj C₂ h2).toLinearMap ∘ₗ g (m - i)) (compT C₁ C₂ m i h0 x) =
      signPow (s * a) • TensorProduct.map ((castObj C₁ rfl).toLinearMap ∘ₗ f a)
        ((castObj C₂ (by omega : m - a + s = m + (r + s) - (a + r))).toLinearMap ∘ₗ g (m - a))
          (compT C₁ C₂ m a (by omega) x) := by
    intro i hi; subst hi; intros; rfl
  exact key _ (by omega) _ _ _

lemma TEM_apply_ne {r s : ℕ} (f : EndMap C₁ r) (g : EndMap C₂ s) (m : ℕ) (x : (TC C₁ C₂).obj m)
    (j : ℕ) (hj0 : j < m + (r + s) + 1) (h : ¬ (r ≤ j ∧ j ≤ m + r)) :
    compT C₁ C₂ _ j hj0 (tensorEndMap f g m x) = 0 := by
  rw [TEM_def, dif_neg h]

lemma compT_cast {m m' : ℕ} (h : m = m') (y : (TC C₁ C₂).obj m) (i : ℕ) (hi : i < m' + 1)
    (hi' : i < m + 1) (hc : m - i = m' - i) :
    compT C₁ C₂ m' i hi (castObj (TC C₁ C₂) h y) =
      TensorProduct.map LinearMap.id (castObj C₂ hc).toLinearMap (compT C₁ C₂ m i hi' y) := by
  subst h; rw [mapc_self]; rfl

lemma compT_Psi (w : Wt C₁ C₂) (m i : ℕ) (hi : i < m + 1) :
    compT C₁ C₂ m i hi (Psi C₁ C₂ w m) = w i (m - i) := rfl

lemma Phi_apply' (x : Vt (TC C₁ C₂)) (p q : ℕ) :
    Phi C₁ C₂ x p q = TensorProduct.map LinearMap.id
    (castObj C₂ (Nat.add_sub_cancel_left (n := p) (m := q))).toLinearMap
    (compT C₁ C₂ (p + q) p (by omega) (x (p + q))) := rfl


lemma cj_TEM {r s : ℕ} (f : EndMap C₁ r) (g : EndMap C₂ s) :
    cj C₁ C₂ (iota (TC C₁ C₂) (tensorEndMap f g)) = Lift1 C₁ C₂ f * Lift2 C₁ C₂ g := by
  apply LinearMap.ext; intro w; funext p q
  rw [cj_apply, Phi_apply', Module.End.mul_apply]
  by_cases hpq : r ≤ p ∧ s ≤ q
  · obtain ⟨a, rfl⟩ : ∃ a, p = a + r := ⟨p - r, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, q = b + s := ⟨q - s, by omega⟩
    rw [iota_apply_eq (TC C₁ C₂) _ _ (a + b) (a + r + (b + s)) (by omega)]
    rw [compT_cast C₁ C₂ _ _ (a + r) _ (by omega) (by omega)]
    rw [TEM_apply_eq C₁ C₂ f g (a + b) _ (a + r) (by omega) a rfl (by omega), compT_Psi]
    rw [Lift1_eq C₁ C₂ f _ a (a + r) (b + s) rfl, Lift2_eq C₁ C₂ g w b a (b + s) rfl]
    rw [map_zsmul, map_zsmul, map_zsmul, signPow_eq]
    congr 1
    rw [← LinearMap.comp_apply (TensorProduct.map LinearMap.id _), ← TensorProduct.map_comp,
      ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
      ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp]
    simp only [LinearMap.id_comp, LinearMap.comp_id]
    exact map_w2 C₁ C₂ w a (by omega) _ _ _ (fun v => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, castObj_trans]
      exact castObj_dep' C₂ g (by omega) v _ _)
  · have hR : (Lift1 C₁ C₂ f) ((Lift2 C₁ C₂ g) w) p q = 0 := by
      by_cases hp : r ≤ p
      · rw [Lift1_eq C₁ C₂ f _ (p - r) p q (by omega), Lift2_lt C₁ C₂ g w _ _ (by omega), map_zero]
      · rw [Lift1_lt C₁ C₂ f _ p q (by omega)]
    rw [hR]
    by_cases hlt : p + q < r + s
    · rw [iota_apply_lt (TC C₁ C₂) _ _ _ hlt, map_zero, map_zero]
    · rw [iota_apply_eq (TC C₁ C₂) _ _ (p + q - (r + s)) (p + q) (by omega)]
      rw [compT_cast C₁ C₂ _ _ p _ (by omega) (by omega)]
      rw [TEM_apply_ne C₁ C₂ f g _ _ p (by omega) (by omega), map_zero, map_zero]

/-! Lift algebra -/

lemma Lift1_comp {r r' : ℕ} (f : EndMap C₁ r) (f' : EndMap C₁ r') :
    Lift1 C₁ C₂ f * Lift1 C₁ C₂ f' = Lift1 C₁ C₂ (compEnd f f') := by
  apply LinearMap.ext; intro w; funext p q
  rw [Module.End.mul_apply]
  by_cases hp : r + r' ≤ p
  · obtain ⟨a, rfl⟩ : ∃ a, p = a + (r + r') := ⟨p - (r + r'), by omega⟩
    rw [Lift1_eq C₁ C₂ f _ (a + r') _ q (by omega), Lift1_eq C₁ C₂ f' w a (a + r') q rfl,
      Lift1_eq C₁ C₂ _ w a _ q rfl, ← LinearMap.comp_apply (TensorProduct.map _ _),
      ← TensorProduct.map_comp, LinearMap.id_comp]
    congr 2
    all_goals (apply LinearMap.ext; intro v
               simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, compEnd, castObj_trans])
  · rw [Lift1_lt C₁ C₂ (compEnd f f') w p q (by omega)]
    by_cases hp' : r ≤ p
    · rw [Lift1_eq C₁ C₂ f _ (p - r) p q (by omega), Lift1_lt C₁ C₂ f' _ _ _ (by omega), map_zero]
    · rw [Lift1_lt C₁ C₂ f _ p q (by omega)]

lemma Lift2_comp {s s' : ℕ} (g : EndMap C₂ s) (g' : EndMap C₂ s') :
    Lift2 C₁ C₂ g * Lift2 C₁ C₂ g' = Lift2 C₁ C₂ (compEnd g g') := by
  apply LinearMap.ext; intro w; funext p q
  rw [Module.End.mul_apply]
  by_cases hq : s + s' ≤ q
  · obtain ⟨b, rfl⟩ : ∃ b, q = b + (s + s') := ⟨q - (s + s'), by omega⟩
    rw [Lift2_eq C₁ C₂ g _ (b + s') p _ (by omega), Lift2_eq C₁ C₂ g' w b p (b + s') rfl,
      Lift2_eq C₁ C₂ _ w b p _ rfl, map_zsmul, smul_smul, ← sg_add, ← add_mul,
      ← LinearMap.comp_apply (TensorProduct.map _ _),
      ← TensorProduct.map_comp, LinearMap.id_comp]
    congr 3
    all_goals (apply LinearMap.ext; intro v
               simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, compEnd, castObj_trans])
  · rw [Lift2_lt C₁ C₂ (compEnd g g') w p q (by omega)]
    by_cases hq' : s ≤ q
    · rw [Lift2_eq C₁ C₂ g _ (q - s) p q (by omega), Lift2_lt C₁ C₂ g' _ _ _ (by omega), map_zero,
        smul_zero]
    · rw [Lift2_lt C₁ C₂ g _ p q (by omega)]

lemma Lift_comm {r s : ℕ} (f : EndMap C₁ r) (g : EndMap C₂ s) :
    Lift2 C₁ C₂ g * Lift1 C₁ C₂ f = (sg (r * s) : ℤ) • (Lift1 C₁ C₂ f * Lift2 C₁ C₂ g) := by
  apply LinearMap.ext; intro w; funext p q
  rw [LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, Pi.smul_apply, Pi.smul_apply]
  by_cases hpq : r ≤ p ∧ s ≤ q
  · obtain ⟨a, rfl⟩ : ∃ a, p = a + r := ⟨p - r, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, q = b + s := ⟨q - s, by omega⟩
    rw [Lift2_eq C₁ C₂ g _ b _ _ rfl, Lift1_eq C₁ C₂ f w a _ b rfl,
      Lift1_eq C₁ C₂ f _ a _ _ rfl, Lift2_eq C₁ C₂ g w b a _ rfl, map_zsmul, smul_smul, ← sg_add,
      ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
      ← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp]
    simp only [LinearMap.id_comp, LinearMap.comp_id]
    congr 2
    ring
  · by_cases hq : s ≤ q
    · have hp : p < r := by omega
      rw [Lift2_eq C₁ C₂ g _ (q - s) p q (by omega), Lift1_lt C₁ C₂ f _ p _ hp,
        Lift1_lt C₁ C₂ f _ p _ hp]
      simp
    · rw [Lift2_lt C₁ C₂ g _ p q (by omega)]
      by_cases hp : r ≤ p
      · rw [Lift1_eq C₁ C₂ f _ (p - r) p q (by omega), Lift2_lt C₁ C₂ g _ _ _ (by omega)]
        simp
      · rw [Lift1_lt C₁ C₂ f _ p q (by omega)]; simp

lemma Lift1_id : Lift1 C₁ C₂ (idEnd C₁) = 1 := by
  apply LinearMap.ext; intro w; funext p q
  rw [Lift1_eq C₁ C₂ _ w p p q rfl]
  show TensorProduct.map LinearMap.id LinearMap.id (w p q) = w p q
  rw [TensorProduct.map_id]; rfl

lemma Lift2_id : Lift2 C₁ C₂ (idEnd C₂) = 1 := by
  apply LinearMap.ext; intro w; funext p q
  rw [Lift2_eq C₁ C₂ _ w q p q rfl, zero_mul, sg_zero, one_smul]
  show TensorProduct.map LinearMap.id LinearMap.id (w p q) = w p q
  rw [TensorProduct.map_id]; rfl

def Lift1H (r : ℕ) : (∀ m : ℕ, C₁.obj m →ₗ[k] C₁.obj (m + r)) →+ EW C₁ C₂ where
  toFun f := Lift1 C₁ C₂ (r := r) f
  map_zero' := by
    apply LinearMap.ext; intro w; funext p q
    show Lift1F C₁ C₂ _ w p q = 0
    unfold Lift1F; split_ifs
    · simp only [Pi.zero_apply, LinearMap.comp_zero, TensorProduct.map_zero_left, LinearMap.zero_apply]
    · rfl
  map_add' f g := by
    apply LinearMap.ext; intro w; funext p q
    show Lift1F C₁ C₂ _ w p q = Lift1F C₁ C₂ _ w p q + Lift1F C₁ C₂ _ w p q
    unfold Lift1F; split_ifs
    · simp only [Pi.add_apply, LinearMap.comp_add, TensorProduct.map_add_left, LinearMap.add_apply]
    · simp

lemma Lift1_add {r : ℕ} (f g : EndMap C₁ r) :
    Lift1 C₁ C₂ (addEnd f g) = Lift1 C₁ C₂ f + Lift1 C₁ C₂ g := (Lift1H C₁ C₂ r).map_add f g

lemma Lift1_zero (r : ℕ) : Lift1 C₁ C₂ (zeroEnd C₁ r) = 0 := (Lift1H C₁ C₂ r).map_zero

lemma Lift1_neg {r : ℕ} (f : EndMap C₁ r) : Lift1 C₁ C₂ (negEnd f) = - Lift1 C₁ C₂ f :=
  map_neg (Lift1H C₁ C₂ r) (show ∀ m : ℕ, C₁.obj m →ₗ[k] C₁.obj (m + r) from f)

lemma Lift1_sub {r : ℕ} (f g : EndMap C₁ r) :
    Lift1 C₁ C₂ (subEnd f g) = Lift1 C₁ C₂ f - Lift1 C₁ C₂ g := by
  unfold subEnd; rw [Lift1_add, Lift1_neg, sub_eq_add_neg]

lemma Lift1_zsmul {r : ℕ} (c : ℤ) (f : EndMap C₁ r) :
    Lift1 C₁ C₂ (zsmulEnd c f) = c • Lift1 C₁ C₂ f :=
  map_zsmul (Lift1H C₁ C₂ r) c (show ∀ m : ℕ, C₁.obj m →ₗ[k] C₁.obj (m + r) from f)

lemma Lift1_cast {r₁ r₂ : ℕ} (h : r₁ = r₂) (f : EndMap C₁ r₁) :
    Lift1 C₁ C₂ (castEnd h f) = Lift1 C₁ C₂ f := by
  subst h; rfl

lemma Lift1_sumFin {r : ℕ} : ∀ (n : ℕ) (F : Fin n → EndMap C₁ r),
    Lift1 C₁ C₂ (sumFinEnd n F) = ∑ i, Lift1 C₁ C₂ (F i)
  | 0, F => by
    show Lift1 C₁ C₂ (zeroEnd C₁ r) = _
    rw [Lift1_zero, Fin.sum_univ_zero]
  | n + 1, F => by
    rw [sumFinEnd, Lift1_add, Lift1_sumFin n, Fin.sum_univ_succ]

def Lift2H (s : ℕ) : (∀ m : ℕ, C₂.obj m →ₗ[k] C₂.obj (m + s)) →+ EW C₁ C₂ where
  toFun g := Lift2 C₁ C₂ (s := s) g
  map_zero' := by
    apply LinearMap.ext; intro w; funext p q
    show Lift2F C₁ C₂ _ w p q = 0
    unfold Lift2F; split_ifs
    · simp only [Pi.zero_apply, LinearMap.comp_zero, TensorProduct.map_zero_right,
        LinearMap.zero_apply, smul_zero]
    · rfl
  map_add' f g := by
    apply LinearMap.ext; intro w; funext p q
    show Lift2F C₁ C₂ _ w p q = Lift2F C₁ C₂ _ w p q + Lift2F C₁ C₂ _ w p q
    unfold Lift2F; split_ifs
    · simp only [Pi.add_apply, LinearMap.comp_add, TensorProduct.map_add_right, LinearMap.add_apply,
        smul_add]
    · simp

lemma Lift2_add {s : ℕ} (f g : EndMap C₂ s) :
    Lift2 C₁ C₂ (addEnd f g) = Lift2 C₁ C₂ f + Lift2 C₁ C₂ g := (Lift2H C₁ C₂ s).map_add f g

lemma Lift2_zero (s : ℕ) : Lift2 C₁ C₂ (zeroEnd C₂ s) = 0 := (Lift2H C₁ C₂ s).map_zero

lemma Lift2_neg {s : ℕ} (f : EndMap C₂ s) : Lift2 C₁ C₂ (negEnd f) = - Lift2 C₁ C₂ f :=
  map_neg (Lift2H C₁ C₂ s) (show ∀ m : ℕ, C₂.obj m →ₗ[k] C₂.obj (m + s) from f)

lemma Lift2_sub {s : ℕ} (f g : EndMap C₂ s) :
    Lift2 C₁ C₂ (subEnd f g) = Lift2 C₁ C₂ f - Lift2 C₁ C₂ g := by
  unfold subEnd; rw [Lift2_add, Lift2_neg, sub_eq_add_neg]

lemma Lift2_zsmul {s : ℕ} (c : ℤ) (f : EndMap C₂ s) :
    Lift2 C₁ C₂ (zsmulEnd c f) = c • Lift2 C₁ C₂ f :=
  map_zsmul (Lift2H C₁ C₂ s) c (show ∀ m : ℕ, C₂.obj m →ₗ[k] C₂.obj (m + s) from f)

lemma Lift2_cast {s₁ s₂ : ℕ} (h : s₁ = s₂) (f : EndMap C₂ s₁) :
    Lift2 C₁ C₂ (castEnd h f) = Lift2 C₁ C₂ f := by
  subst h; rfl

lemma Lift2_sumFin {s : ℕ} : ∀ (n : ℕ) (F : Fin n → EndMap C₂ s),
    Lift2 C₁ C₂ (sumFinEnd n F) = ∑ i, Lift2 C₁ C₂ (F i)
  | 0, F => by
    show Lift2 C₁ C₂ (zeroEnd C₂ s) = _
    rw [Lift2_zero, Fin.sum_univ_zero]
  | n + 1, F => by
    rw [sumFinEnd, Lift2_add, Lift2_sumFin n, Fin.sum_univ_succ]

end tens2

end OMAh390

namespace OMAh390
open OMA.S_mo_390211
open scoped TensorProduct

section tens3
variable {k : Type} [CommRing k] (C₁ C₂ : NonNegChainComplex k)

lemma tmap_sub_left {M N M' N' : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']
    (L1 L2 : M →ₗ[k] N) (t : ℤ) (P : M' →ₗ[k] N') (z : M ⊗[k] M') :
    TensorProduct.map (L1 - t • L2) P z = TensorProduct.map L1 P z - t • TensorProduct.map L2 P z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.sub_apply, LinearMap.smul_apply,
      TensorProduct.sub_tmul, TensorProduct.smul_tmul']
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]; abel

lemma tmap_sub_right {M N M' N' : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']
    (P : M →ₗ[k] N) (L1 L2 : M' →ₗ[k] N') (t : ℤ) (z : M ⊗[k] M') :
    TensorProduct.map P (L1 - t • L2) z = TensorProduct.map P L1 z - t • TensorProduct.map P L2 z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.sub_apply, LinearMap.smul_apply,
      TensorProduct.tmul_sub, TensorProduct.tmul_smul]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]; abel

lemma tmap_comp_apply {M N O M' N' O' : Type} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] [AddCommGroup O] [Module k O]
    [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N'] [AddCommGroup O'] [Module k O']
    (f : N →ₗ[k] O) (g : M →ₗ[k] N) (f' : N' →ₗ[k] O') (g' : M' →ₗ[k] N') (z : M ⊗[k] M') :
    TensorProduct.map f f' (TensorProduct.map g g' z) = TensorProduct.map (f ∘ₗ g) (f' ∘ₗ g') z := by
  rw [TensorProduct.map_comp]; rfl

lemma Lift1_D {r : ℕ} (f : EndMap C₁ (r + 1)) :
    dW C₁ C₂ * Lift1 C₁ C₂ f - (sg (r + 1) : ℤ) • (Lift1 C₁ C₂ f * dW C₁ C₂) =
      Lift1 C₁ C₂ (diffEnd f) := by
  apply LinearMap.ext; intro w; funext p q
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Pi.sub_apply,
    Pi.smul_apply]
  rw [dW_apply]
  by_cases hp : r ≤ p
  · obtain ⟨a, rfl⟩ : ∃ a, p = a + r := ⟨p - r, by omega⟩
    rcases a with _ | a
    · rw [Lift1_eq C₁ C₂ f w 0 (0 + r + 1) q (by omega), Lift1_lt C₁ C₂ f w (0 + r) (q + 1) (by omega),
        Lift1_lt C₁ C₂ f (dW C₁ C₂ w) (0 + r) q (by omega), Lift1_eq C₁ C₂ (diffEnd f) w 0 (0 + r) q rfl]
      simp only [map_zero, smul_zero, add_zero, sub_zero, tmap_comp_apply, LinearMap.id_comp]
      congr 2
      apply LinearMap.ext; intro v
      simp only [diffEnd, LinearMap.comp_apply, LinearEquiv.coe_coe, castObj_trans]
      exact (castObj_d C₁ _ _ _ _).symm
    · rw [Lift1_eq C₁ C₂ f w (a + 1) (a + 1 + r + 1) q (by omega),
        Lift1_eq C₁ C₂ f w a (a + 1 + r) (q + 1) (by omega),
        Lift1_eq C₁ C₂ f (dW C₁ C₂ w) a (a + 1 + r) q (by omega),
        Lift1_eq C₁ C₂ (diffEnd f) w (a + 1) (a + 1 + r) q rfl, dW_apply]
      have hd : (diffEnd f (a + 1) : C₁.obj (a + 1) →ₗ[k] C₁.obj (a + 1 + r)) =
          (C₁.d (a + 1 + r)).comp (f (a + 1)) - signPow (r + 1) •
            ((castObj C₁ (by omega : a + (r + 1) = a + 1 + r)).toLinearMap.comp ((f a).comp (C₁.d a))) := rfl
      rw [hd, LinearMap.comp_sub, LinearMap.comp_smul, tmap_sub_left, map_add, map_zsmul,
        smul_add, smul_smul]
      simp only [tmap_comp_apply, LinearMap.id_comp, LinearMap.comp_id]
      have hs : sg (a + 1 + r) = sg (r + 1) * sg a := by rw [← sg_add]; congr 1; omega
      rw [hs, signPow_eq]
      have e1 : TensorProduct.map (C₁.d (a + 1 + r) ∘ₗ (castObj C₁ (by omega : a + 1 + (r + 1) = a + 1 + r + 1)).toLinearMap ∘ₗ f (a + 1))
          (LinearMap.id : C₂.obj q →ₗ[k] C₂.obj q) (w (a + 1) q) =
          TensorProduct.map ((castObj C₁ (rfl : a + 1 + r = a + 1 + r)).toLinearMap ∘ₗ C₁.d (a + 1 + r) ∘ₗ f (a + 1))
          LinearMap.id (w (a + 1) q) := rfl
      have e2 : TensorProduct.map ((castObj C₁ (by omega : a + (r + 1) = a + 1 + r)).toLinearMap ∘ₗ f a)
          (C₂.d q) (w a (q + 1)) =
          TensorProduct.map ((castObj C₁ (by omega : a + (r + 1) = a + 1 + r)).toLinearMap ∘ₗ f a)
          (C₂.d q ∘ₗ LinearMap.id) (w a (q + 1)) := rfl
      have e3 : TensorProduct.map (((castObj C₁ (by omega : a + (r + 1) = a + 1 + r)).toLinearMap ∘ₗ f a) ∘ₗ C₁.d a)
          (LinearMap.id : C₂.obj q →ₗ[k] C₂.obj q) (w (a + 1) q) =
          TensorProduct.map ((castObj C₁ (rfl : a + 1 + r = a + 1 + r)).toLinearMap ∘ₗ
            (castObj C₁ (by omega : a + (r + 1) = a + 1 + r)).toLinearMap ∘ₗ f a ∘ₗ C₁.d a)
          LinearMap.id (w (a + 1) q) := rfl
      rw [e1, e3]
      abel_nf
  · rw [Lift1_lt C₁ C₂ f w (p + 1) q (by omega), Lift1_lt C₁ C₂ f w p (q + 1) (by omega),
      Lift1_lt C₁ C₂ f (dW C₁ C₂ w) p q (by omega), Lift1_lt C₁ C₂ (diffEnd f) w p q (by omega)]
    simp

lemma Lift2_D {s : ℕ} (g : EndMap C₂ (s + 1)) :
    dW C₁ C₂ * Lift2 C₁ C₂ g - (sg (s + 1) : ℤ) • (Lift2 C₁ C₂ g * dW C₁ C₂) =
      Lift2 C₁ C₂ (diffEnd g) := by
  apply LinearMap.ext; intro w; funext p q
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Pi.sub_apply,
    Pi.smul_apply]
  rw [dW_apply]
  have hs1 : sg (s * p) = sg p * sg ((s + 1) * p) := by
    rw [← sg_add]; apply sg_congr; ring_nf; omega
  by_cases hq : s ≤ q
  · obtain ⟨b, rfl⟩ : ∃ b, q = b + s := ⟨q - s, by omega⟩
    rcases b with _ | b
    · rw [Lift2_lt C₁ C₂ g w (p + 1) (0 + s) (by omega),
        Lift2_eq C₁ C₂ g w 0 p (0 + s + 1) (by omega),
        Lift2_lt C₁ C₂ g (dW C₁ C₂ w) p (0 + s) (by omega),
        Lift2_eq C₁ C₂ (diffEnd g) w 0 p (0 + s) rfl]
      simp only [map_zero, smul_zero, zero_add, sub_zero, map_zsmul, smul_smul, tmap_comp_apply,
        LinearMap.id_comp]
      rw [hs1]
      congr 3
      apply LinearMap.ext; intro v
      simp only [diffEnd, LinearMap.comp_apply, LinearEquiv.coe_coe, castObj_trans]
      exact (castObj_d C₂ _ _ _ _).symm
    · rw [Lift2_eq C₁ C₂ g w b (p + 1) (b + 1 + s) (by omega),
        Lift2_eq C₁ C₂ g w (b + 1) p (b + 1 + s + 1) (by omega),
        Lift2_eq C₁ C₂ g (dW C₁ C₂ w) b p (b + 1 + s) (by omega),
        Lift2_eq C₁ C₂ (diffEnd g) w (b + 1) p (b + 1 + s) rfl, dW_apply]
      have hd : (diffEnd g (b + 1) : C₂.obj (b + 1) →ₗ[k] C₂.obj (b + 1 + s)) =
          (C₂.d (b + 1 + s)).comp (g (b + 1)) - signPow (s + 1) •
            ((castObj C₂ (by omega : b + (s + 1) = b + 1 + s)).toLinearMap.comp ((g b).comp (C₂.d b))) := rfl
      rw [hd, LinearMap.comp_sub, LinearMap.comp_smul, tmap_sub_right]
      simp only [map_add, map_zsmul, smul_add, smul_sub, smul_smul, tmap_comp_apply,
        LinearMap.id_comp, LinearMap.comp_id]
      have hs2 : sg ((s + 1) * (p + 1)) = sg (s + 1) * sg ((s + 1) * p) := by
        rw [← sg_add]; congr 1; ring
      rw [hs2, hs1, signPow_eq]
      have e1 : TensorProduct.map (LinearMap.id : C₁.obj p →ₗ[k] C₁.obj p)
          (C₂.d (b + 1 + s) ∘ₗ (castObj C₂ (by omega : b + 1 + (s + 1) = b + 1 + s + 1)).toLinearMap ∘ₗ g (b + 1))
          (w p (b + 1)) =
          TensorProduct.map LinearMap.id
          ((castObj C₂ (rfl : b + 1 + s = b + 1 + s)).toLinearMap ∘ₗ C₂.d (b + 1 + s) ∘ₗ g (b + 1))
          (w p (b + 1)) := rfl
      have e3 : TensorProduct.map (LinearMap.id : C₁.obj p →ₗ[k] C₁.obj p)
          (((castObj C₂ (by omega : b + (s + 1) = b + 1 + s)).toLinearMap ∘ₗ g b) ∘ₗ C₂.d b)
          (w p (b + 1)) =
          TensorProduct.map LinearMap.id ((castObj C₂ (rfl : b + 1 + s = b + 1 + s)).toLinearMap ∘ₗ
            (castObj C₂ (by omega : b + (s + 1) = b + 1 + s)).toLinearMap ∘ₗ g b ∘ₗ C₂.d b)
          (w p (b + 1)) := rfl
      rw [e1, e3]
      module
  · rw [Lift2_lt C₁ C₂ g w (p + 1) q (by omega), Lift2_lt C₁ C₂ g w p (q + 1) (by omega),
      Lift2_lt C₁ C₂ g (dW C₁ C₂ w) p q (by omega), Lift2_lt C₁ C₂ (diffEnd g) w p q (by omega)]
    simp

lemma Lift1_chain (f : EndMap C₁ 0) (hf : IsChainMap f) :
    dW C₁ C₂ * Lift1 C₁ C₂ f - (sg 0 : ℤ) • (Lift1 C₁ C₂ f * dW C₁ C₂) = 0 := by
  apply LinearMap.ext; intro w; funext p q
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Pi.sub_apply,
    Pi.smul_apply, LinearMap.zero_apply, Pi.zero_apply]
  rw [dW_apply, Lift1_eq C₁ C₂ f w (p + 1) (p + 1) q rfl, Lift1_eq C₁ C₂ f w p p (q + 1) rfl,
    Lift1_eq C₁ C₂ f (dW C₁ C₂ w) p p q rfl, dW_apply, sg_zero, one_smul, map_add, map_zsmul]
  simp only [tmap_comp_apply, LinearMap.id_comp, LinearMap.comp_id]
  have hc : C₁.d p ∘ₗ (castObj C₁ (rfl : p + 1 + 0 = p + 1)).toLinearMap ∘ₗ f (p + 1) =
      ((castObj C₁ (rfl : p + 0 = p)).toLinearMap ∘ₗ f p) ∘ₗ C₁.d p :=
    LinearMap.ext fun v => hf p v
  rw [hc]
  abel

lemma Lift2_chain (g : EndMap C₂ 0) (hg : IsChainMap g) :
    dW C₁ C₂ * Lift2 C₁ C₂ g - (sg 0 : ℤ) • (Lift2 C₁ C₂ g * dW C₁ C₂) = 0 := by
  apply LinearMap.ext; intro w; funext p q
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Pi.sub_apply,
    Pi.smul_apply, LinearMap.zero_apply, Pi.zero_apply]
  rw [dW_apply, Lift2_eq C₁ C₂ g w q (p + 1) q rfl, Lift2_eq C₁ C₂ g w (q + 1) p (q + 1) rfl,
    Lift2_eq C₁ C₂ g (dW C₁ C₂ w) q p q rfl, dW_apply, sg_zero, one_smul, map_add, map_zsmul]
  simp only [zero_mul, sg_zero, one_smul, map_zsmul, tmap_comp_apply, LinearMap.id_comp,
    LinearMap.comp_id]
  have hc : C₂.d q ∘ₗ (castObj C₂ (rfl : q + 1 + 0 = q + 1)).toLinearMap ∘ₗ g (q + 1) =
      ((castObj C₂ (rfl : q + 0 = q)).toLinearMap ∘ₗ g q) ∘ₗ C₂.d q :=
    LinearMap.ext fun v => hg q v
  rw [hc]
  abel

/-! the two embeddings -/

def Aop {r : ℕ} (f : EndMap C₁ r) : EC (TC C₁ C₂) := iota (TC C₁ C₂) (tensorEndMap f (idEnd C₂))
def Bop {s : ℕ} (g : EndMap C₂ s) : EC (TC C₁ C₂) := iota (TC C₁ C₂) (tensorEndMap (idEnd C₁) g)

lemma cj_A {r : ℕ} (f : EndMap C₁ r) : cj C₁ C₂ (Aop C₁ C₂ f) = Lift1 C₁ C₂ f := by
  rw [Aop, cj_TEM, Lift2_id, mul_one]

lemma cj_B {s : ℕ} (g : EndMap C₂ s) : cj C₁ C₂ (Bop C₁ C₂ g) = Lift2 C₁ C₂ g := by
  rw [Bop, cj_TEM, Lift1_id, one_mul]

lemma AB_TEM {r s : ℕ} (f : EndMap C₁ r) (g : EndMap C₂ s) :
    Aop C₁ C₂ f * Bop C₁ C₂ g = iota (TC C₁ C₂) (tensorEndMap f g) := by
  apply cj_inj; rw [map_mul, cj_A, cj_B, cj_TEM]

lemma BA_comm {r s : ℕ} (f : EndMap C₁ r) (g : EndMap C₂ s) :
    Bop C₁ C₂ g * Aop C₁ C₂ f = (sg (r * s) : ℤ) • (Aop C₁ C₂ f * Bop C₁ C₂ g) := by
  apply cj_inj; rw [map_mul, map_zsmul, map_mul, cj_A, cj_B, Lift_comm]

lemma A_mul {r r' : ℕ} (f : EndMap C₁ r) (f' : EndMap C₁ r') :
    Aop C₁ C₂ f * Aop C₁ C₂ f' = Aop C₁ C₂ (compEnd f f') := by
  apply cj_inj; rw [map_mul, cj_A, cj_A, cj_A, Lift1_comp]

lemma B_mul {s s' : ℕ} (g : EndMap C₂ s) (g' : EndMap C₂ s') :
    Bop C₁ C₂ g * Bop C₁ C₂ g' = Bop C₁ C₂ (compEnd g g') := by
  apply cj_inj; rw [map_mul, cj_B, cj_B, cj_B, Lift2_comp]

lemma A_D {r : ℕ} (f : EndMap C₁ (r + 1)) :
    Dm (TC C₁ C₂) (Aop C₁ C₂ f) = Aop C₁ C₂ (diffEnd f) := by
  apply cj_inj
  rw [Dm_apply, Aop, sig_iota, ← Aop, map_sub, map_mul, map_mul, map_zsmul, cj_dC, cj_A, cj_A,
    smul_mul_assoc]
  exact Lift1_D C₁ C₂ f

lemma B_D {s : ℕ} (g : EndMap C₂ (s + 1)) :
    Dm (TC C₁ C₂) (Bop C₁ C₂ g) = Bop C₁ C₂ (diffEnd g) := by
  apply cj_inj
  rw [Dm_apply, Bop, sig_iota, ← Bop, map_sub, map_mul, map_mul, map_zsmul, cj_dC, cj_B, cj_B,
    smul_mul_assoc, zero_add]
  exact Lift2_D C₁ C₂ g

lemma A_chain (f : EndMap C₁ 0) (hf : IsChainMap f) : Dm (TC C₁ C₂) (Aop C₁ C₂ f) = 0 := by
  apply cj_inj
  rw [Dm_apply, Aop, sig_iota, ← Aop, map_sub, map_mul, map_mul, map_zsmul, cj_dC, cj_A,
    smul_mul_assoc, map_zero]
  exact Lift1_chain C₁ C₂ f hf

lemma B_chain (g : EndMap C₂ 0) (hg : IsChainMap g) : Dm (TC C₁ C₂) (Bop C₁ C₂ g) = 0 := by
  apply cj_inj
  rw [Dm_apply, Bop, sig_iota, ← Bop, map_sub, map_mul, map_mul, map_zsmul, cj_dC, cj_B,
    smul_mul_assoc, map_zero]
  exact Lift2_chain C₁ C₂ g hg

lemma A_zero (r : ℕ) : Aop C₁ C₂ (zeroEnd C₁ r) = 0 := by
  apply cj_inj; rw [cj_A, Lift1_zero, map_zero]

lemma B_zero (s : ℕ) : Bop C₁ C₂ (zeroEnd C₂ s) = 0 := by
  apply cj_inj; rw [cj_B, Lift2_zero, map_zero]

lemma A_id : Aop C₁ C₂ (idEnd C₁) = 1 := by
  apply cj_inj; rw [cj_A, Lift1_id, map_one]

lemma B_id : Bop C₁ C₂ (idEnd C₂) = 1 := by
  apply cj_inj; rw [cj_B, Lift2_id, map_one]

end tens3
end OMAh390

namespace OMAh390
open OMA.S_mo_390211

section listpart
variable {E : Type*} [Ring E] {G : Type*} [Monoid G]

lemma Bd_rep_expand : ∀ (n : ℕ) (f : List Lt → E), Bd f (List.replicate n Lt.e) =
    ∑ i : Fin n, (sg i.1 : ℤ) • (f (List.replicate i.1 Lt.e ++ Lt.z :: List.replicate (n - (i.1 + 1)) Lt.e) -
      f (List.replicate i.1 Lt.e ++ Lt.o :: List.replicate (n - (i.1 + 1)) Lt.e))
  | 0, f => by rw [Fin.sum_univ_zero]; rfl
  | n + 1, f => by
    rw [List.replicate_succ]
    simp only [Bd]
    rw [Bd_rep_expand n, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.replicate_zero, List.nil_append, sg_zero, one_smul,
      List.replicate_succ, List.cons_append, sg_succ, neg_smul, Finset.sum_neg_distrib,
      Nat.add_sub_add_right, zero_add, Nat.add_sub_cancel]
    abel

lemma Bd_Ph_expand (Z : List G → E) (g : List G) (n : ℕ) (hg : g.length = n + 2) :
    Bd (Ph Z [] g) (List.replicate (n + 1) Lt.e) =
      ∑ i : Fin (n + 1), (sg i.1 : ℤ) • (Z (mergeL i.1 g) - Z (g.take (i.1 + 1)) * Z (g.drop (i.1 + 1))) := by
  rw [Bd_rep_expand]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.2
  have hins : ∀ a : Lt, List.replicate i.1 Lt.e ++ a :: List.replicate (n + 1 - (i.1 + 1)) Lt.e =
      insAt i.1 a (List.replicate (i.1 + (n - i.1)) Lt.e) := by
    intro a
    have := insAt_append a (List.replicate i.1 Lt.e) (List.replicate (n - i.1) Lt.e)
    rw [List.length_replicate] at this
    rw [List.replicate_add, this]
    congr 3
    all_goals omega
  have hmL := length_mergeL i.1 g (by omega)
  rw [hins, hins, Ph_Z Z i.1 [] g _ (by simp; omega) (by simp),
    Ph_rep Z _ (i.1 + (n - i.1)) (by omega),
    Ph_O Z i.1 [] g _ (by simp; omega) (by simp),
    List.take_replicate, List.drop_replicate, min_eq_left (by omega), Nat.add_sub_cancel_left]
  have hl1 : (g.take (i.1 + 1)).length = i.1 + 1 := by simp; omega
  have hl2 : (g.drop (i.1 + 1)).length = (n - i.1) + 1 := by simp; omega
  rw [Ph_rep Z _ i.1 hl1, Ph_rep Z _ (n - i.1) hl2]

end listpart

section listpart2
variable {G : Type} [Group G]

lemma take_ofFn' {n : ℕ} (g : Fin (n + 2) → G) (i : Fin (n + 1)) :
    (List.ofFn g).take (i.1 + 1) = List.ofFn (leftTuple i g) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_ofFn]; omega
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_ofFn, leftTuple]

lemma drop_ofFn' {n : ℕ} (g : Fin (n + 2) → G) (i : Fin (n + 1)) :
    (List.ofFn g).drop (i.1 + 1) = List.ofFn (rightTuple i g) := by
  apply List.ext_getElem
  · simp only [List.length_drop, List.length_ofFn]; omega
  · intro j h1 h2
    simp only [List.getElem_drop, List.getElem_ofFn, rightTuple]

lemma mergeL_ofFn : ∀ (i n : ℕ) (hi : i < n + 1) (g : Fin (n + 2) → G),
    mergeL i (List.ofFn g) = List.ofFn (mergeTuple ⟨i, hi⟩ g)
  | 0, n, hi, g => by
    rw [List.ofFn_succ (f := g), List.ofFn_succ (f := fun j => g j.succ),
      List.ofFn_succ (f := mergeTuple _ g)]
    show g 0 * g (Fin.succ 0) :: _ = _
    rw [List.cons.injEq]
    constructor
    · unfold mergeTuple
      rw [dif_neg (by simp), dif_pos (by simp)]; rfl
    · apply congrArg List.ofFn; funext j
      unfold mergeTuple
      simp only [Fin.val_succ]
      split_ifs <;> first | omega | rfl | contradiction
  | i + 1, n, hi, g => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [List.ofFn_succ (f := g), List.ofFn_succ (f := mergeTuple _ g)]
    show g 0 :: mergeL i (List.ofFn fun j => g j.succ) = _
    rw [mergeL_ofFn i n (by omega), List.cons.injEq]
    constructor
    · unfold mergeTuple
      rw [dif_pos (by simp)]; rfl
    · apply congrArg List.ofFn; funext j
      unfold mergeTuple
      simp only [Fin.val_succ]
      split_ifs <;> first | omega | rfl | contradiction

end listpart2

section homog
variable {k : Type} [CommRing k] (C : NonNegChainComplex k)

def SH (n : ℕ) : AddSubgroup (EC C) where
  carrier := {F | ∃ f : EndMap C n, iota C f = F}
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨addEnd f g, iota_add C f g⟩
  zero_mem' := ⟨zeroEnd C n, iota_zero C n⟩
  neg_mem' := by
    rintro _ ⟨f, rfl⟩; exact ⟨negEnd f, iota_neg C f⟩

lemma SH_mul {a b : ℕ} {F F' : EC C} (h : F ∈ SH C a) (h' : F' ∈ SH C b) : F * F' ∈ SH C (a + b) := by
  obtain ⟨f, rfl⟩ := h; obtain ⟨g, rfl⟩ := h'
  exact ⟨compEnd f g, iota_comp C f g⟩

lemma SH_cast {a b : ℕ} (hab : a = b) {F : EC C} (h : F ∈ SH C a) : F ∈ SH C b := by
  subst hab; exact h

lemma iota_mem {n : ℕ} (f : EndMap C n) : iota C f ∈ SH C n := ⟨f, rfl⟩

lemma iota_piE {n : ℕ} {F : EC C} (h : F ∈ SH C n) : iota C (piE C n F) = F := by
  obtain ⟨f, rfl⟩ := h; rw [piE_iota]

variable {G : Type*} [Monoid G] (X : List G → EC C)

lemma Ph_mem (hX : ∀ l : List G, l ≠ [] → X l ∈ SH C (l.length - 1)) :
    ∀ (w : List Lt) (acc g : List G), g.length = w.length + 1 →
    Ph X acc g w ∈ SH C (acc.length + edeg w)
  | [], acc, g, hl => by
    rw [Ph_nil]
    exact SH_cast C (by simp at hl ⊢; simp [edeg]; omega)
      (hX _ (List.ne_nil_of_length_pos (by simp at *; omega)))
  | Lt.z :: w, acc, [], h => by simp at h
  | Lt.z :: w, acc, [_], h => by simp at h
  | Lt.z :: w, acc, c :: h :: t, hl => by
    rw [Ph_z]; exact Ph_mem hX w _ _ (by simp at hl ⊢; omega)
  | Lt.e :: w, acc, [], h => by simp at h
  | Lt.e :: w, acc, c :: t, hl => by
    rw [Ph_e]
    exact SH_cast C (by simp [edeg]; omega) (Ph_mem hX w _ _ (by simp at hl ⊢; omega))
  | Lt.o :: w, acc, [], h => by simp at h
  | Lt.o :: w, acc, c :: t, hl => by
    rw [Ph_o]
    exact SH_cast C (by simp [edeg]) (SH_mul C (hX _ (by simp))
      (Ph_mem hX w _ _ (by simp at hl ⊢; omega)))

lemma Dl_mem (S : AddSubgroup (EC C)) : ∀ (w : List Lt) (F : List Lt → List Lt → EC C),
    (∀ u v, u.length = w.length → v.length = w.length → edeg u + edeg v = edeg w → F u v ∈ S) →
    Dl F w ∈ S
  | [], F, h => h [] [] rfl rfl rfl
  | Lt.z :: w, F, h => Dl_mem S w _ (fun u v hu hv he => h _ _ (by simp [hu]) (by simp [hv])
      (by simp [edeg, he]))
  | Lt.o :: w, F, h => Dl_mem S w _ (fun u v hu hv he => h _ _ (by simp [hu]) (by simp [hv])
      (by simp [edeg, he]))
  | Lt.e :: w, F, h => by
    simp only [Dl]
    refine S.add_mem (Dl_mem S w _ (fun u v hu hv he => h _ _ (by simp [hu]) (by simp [hv])
      (by simp [edeg]; omega))) (Dl_mem S w _ (fun u v hu hv he => S.zsmul_mem (h _ _ (by simp [hu])
      (by simp [hv]) (by simp [edeg]; omega)) _))

lemma Hr_mem (Y : List G → EC C)
    (hX : ∀ l : List G, l ≠ [] → X l ∈ SH C (l.length - 1))
    (hY : ∀ l : List G, l ≠ [] → Y l ∈ SH C (l.length - 1))
    (g : List G) (n : ℕ) (hg : g.length = n + 1) : Hr X Y g ∈ SH C n := by
  rw [Hr_eq X Y g n hg]
  apply Dl_mem C (SH C n)
  intro u v hu hv he
  simp only [List.length_replicate, edeg_rep] at hu hv he
  have h1 := Ph_mem C X hX u [] g (by omega)
  have h2 := Ph_mem C Y hY v [] g (by omega)
  simp only [List.length_nil, zero_add] at h1 h2
  exact SH_cast C he (SH_mul C h1 h2)

end homog

section normpart
variable {E : Type*} [Ring E] {G : Type*} [Monoid G]

def AdmE : List Lt → List Lt → Prop
  | [], [] => True
  | Lt.e :: u, Lt.o :: v => AdmE u v
  | Lt.z :: u, Lt.e :: v => AdmE u v
  | _, _ => False

lemma Dl_zero_rep : ∀ (n : ℕ) (F : List Lt → List Lt → E),
    (∀ u v, AdmE u v → u.length = n → F u v = 0) → Dl F (List.replicate n Lt.e) = 0
  | 0, F, h => h [] [] trivial rfl
  | n + 1, F, h => by
    rw [List.replicate_succ]
    simp only [Dl]
    rw [Dl_zero_rep n _ (fun u v huv hu => h (Lt.e :: u) (Lt.o :: v) huv (by simp [hu])),
      Dl_zero_rep n _ (fun u v huv hu => by rw [h (Lt.z :: u) (Lt.e :: v) huv (by simp [hu]),
        smul_zero]), add_zero]

variable (X Y : List G → E)

lemma norm_vanish (hX : ∀ l : List G, 2 ≤ l.length → (1 : G) ∈ l → X l = 0)
    (hY : ∀ l : List G, 2 ≤ l.length → (1 : G) ∈ l → Y l = 0) :
    ∀ (u v : List Lt), AdmE u v → ∀ (ax ay : List G) (c : G) (t : List G) (M : E),
    t.length = u.length → ((1 : G) ∈ ax ∨ (1 : G) ∈ ay ∨ c = 1 ∨ (1 : G) ∈ t) →
    1 ≤ ax.length + ay.length + t.length →
    Ph X ax ((ay ++ [c]).prod :: t) u * M * Ph Y ay (c :: t) v = 0
  | [], [], _, ax, ay, c, t, M, ht, h1, hl => by
    simp only [List.length_nil, List.length_eq_zero_iff] at ht
    subst ht
    rw [Ph_nil, Ph_nil]
    rcases h1 with h1 | h1 | h1 | h1
    · rw [hX _ (by simp; rcases ax with _ | _ <;> simp at h1 ⊢) (by simp [h1])]; simp
    · rw [hY _ (by simp; rcases ay with _ | _ <;> simp at h1 ⊢) (by simp [h1])]; simp
    · subst h1
      rcases ay with _ | ⟨a, ay⟩
      · rw [hX _ (by simp at hl ⊢; omega) (by simp)]; simp
      · rw [hY _ (by simp) (by simp)]; simp
    · simp at h1
  | Lt.z :: u, Lt.e :: v, huv, ax, ay, c, t, M, ht, h1, hl => by
    rcases t with _ | ⟨h, t⟩
    · simp at ht
    rw [Ph_z, Ph_e]
    have := norm_vanish hX hY u v huv ax (ay ++ [c]) h t M (by simp at ht ⊢; omega)
      (by simp at h1 ⊢; tauto) (by simp at hl ⊢; omega)
    rwa [List.prod_append, List.prod_singleton] at this
  | Lt.e :: u, Lt.o :: v, huv, ax, ay, c, t, M, ht, h1, hl => by
    rcases t with _ | ⟨h, t⟩
    · simp at ht
    rw [Ph_e, Ph_o]
    by_cases hb : (1 : G) ∈ ay ∨ (c = 1 ∧ ay ≠ [])
    · rw [hY _ (by rcases hb with hb | ⟨_, hb⟩ <;> (rcases ay with _ | _ <;> simp at hb ⊢))
        (by rcases hb with hb | ⟨hb, _⟩ <;> simp [hb])]
      simp
    · have := norm_vanish hX hY u v huv (ax ++ [(ay ++ [c]).prod]) [] h t (M * Y (ay ++ [c]))
        (by simp at ht ⊢; omega) ?_ (by simp; omega)
      · simp only [List.nil_append, List.prod_singleton] at this
        simpa only [mul_assoc] using this
      · push Not at hb
        rcases h1 with h1 | h1 | h1 | h1
        · left; simp [h1]
        · exact absurd h1 hb.1
        · left
          have : ay = [] := hb.2 h1
          subst this; subst h1; simp
        · right; right; simp at h1; tauto
  | [], _ :: _, h, _, _, _, _, _, _, _, _ => by simp [AdmE] at h
  | _ :: _, [], h, _, _, _, _, _, _, _, _ => by simp [AdmE] at h
  | Lt.z :: _, Lt.z :: _, h, _, _, _, _, _, _, _, _ => by simp [AdmE] at h
  | Lt.z :: _, Lt.o :: _, h, _, _, _, _, _, _, _, _ => by simp [AdmE] at h
  | Lt.e :: _, Lt.e :: _, h, _, _, _, _, _, _, _, _ => by simp [AdmE] at h
  | Lt.e :: _, Lt.z :: _, h, _, _, _, _, _, _, _, _ => by simp [AdmE] at h
  | Lt.o :: _, _ :: _, h, _, _, _, _, _, _, _, _ => by simp [AdmE] at h

lemma Hr_norm (hX : ∀ l : List G, 2 ≤ l.length → (1 : G) ∈ l → X l = 0)
    (hY : ∀ l : List G, 2 ≤ l.length → (1 : G) ∈ l → Y l = 0)
    (g : List G) (h2 : 2 ≤ g.length) (h1 : (1 : G) ∈ g) : Hr X Y g = 0 := by
  obtain ⟨c, t, rfl⟩ : ∃ c t, g = c :: t := by
    rcases g with _ | ⟨c, t⟩
    · simp at h2
    · exact ⟨c, t, rfl⟩
  rw [Hr_eq X Y _ t.length (by simp)]
  apply Dl_zero_rep
  intro u v huv hu
  have := norm_vanish X Y hX hY u v huv [] [] c t 1 hu.symm (by simp at h1; tauto)
    (by simp at h2 ⊢; omega)
  simpa using this

end normpart

end OMAh390

namespace OMAh390
open OMA.S_mo_390211
open scoped TensorProduct

lemma getD_ofFn {G : Type} {n : ℕ} (g : Fin (n + 1) → G) (d : G) (j : Fin (n + 1)) :
    (List.ofFn g).getD j.1 d = g j := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.2), List.getElem_ofFn]

lemma exists_ofFn {G : Type} (l : List G) (hl : l ≠ []) :
    ∃ (n : ℕ) (g : Fin (n + 1) → G), l = List.ofFn g := by
  obtain ⟨n, hn⟩ : ∃ n, l.length = n + 1 := ⟨l.length - 1, by
    have := List.length_pos_of_ne_nil hl; omega⟩
  refine ⟨n, fun j => l[j.1]'(by omega), ?_⟩
  apply List.ext_getElem
  · simp [hn]
  · intro j h1 h2; simp only [List.getElem_ofFn]

section rhs
variable {k : Type} [CommRing k] (C : NonNegChainComplex k) {E : Type*} [Ring E]

lemma rhs_expand (Φ : ∀ r : ℕ, EndMap C r → E)
    (hsum : ∀ r m (F : Fin m → EndMap C r), Φ r (sumFinEnd m F) = ∑ i, Φ r (F i))
    (hzs : ∀ r (c : ℤ) (f : EndMap C r), Φ r (zsmulEnd c f) = c • Φ r f)
    (hsub : ∀ r (f g : EndMap C r), Φ r (subEnd f g) = Φ r f - Φ r g)
    (hcast : ∀ r₁ r₂ (h : r₁ = r₂) (f : EndMap C r₁), Φ r₂ (castEnd h f) = Φ r₁ f)
    (hcomp : ∀ r s (f : EndMap C r) (g : EndMap C s), Φ (r + s) (compEnd f g) = Φ r f * Φ s g)
    (n : ℕ) (a : Fin (n + 1) → EndMap C n) (b : ∀ i : Fin (n + 1), EndMap C i.1)
    (c : ∀ i : Fin (n + 1), EndMap C (n - i.1)) :
    Φ n (sumFinEnd (n + 1) (fun i => zsmulEnd (signPow i.1) (subEnd (a i)
      (castEnd (by omega : i.1 + (n - i.1) = n) (compEnd (b i) (c i)))))) =
      ∑ i : Fin (n + 1), (sg i.1 : ℤ) • (Φ n (a i) - Φ i.1 (b i) * Φ (n - i.1) (c i)) := by
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hzs, hsub, hcast, hcomp, signPow_eq]

end rhs

lemma list_rhs {E : Type*} [Ring E] {G : Type} [Group G] (Z : List G → E) (n : ℕ)
    (g : Fin (n + 2) → G) :
    Bd (Ph Z [] (List.ofFn g)) (List.replicate (n + 1) Lt.e) =
      ∑ i : Fin (n + 1), (sg i.1 : ℤ) • (Z (List.ofFn (mergeTuple i g)) -
        Z (List.ofFn (leftTuple i g)) * Z (List.ofFn (rightTuple i g))) := by
  rw [Bd_Ph_expand Z _ n (by simp)]
  apply Finset.sum_congr rfl
  intro i _
  rw [mergeL_ofFn i.1 n i.2, take_ofFn', drop_ofFn']

section assemble
variable {k G : Type} [CommRing k] [Group G] (C₁ C₂ : NonNegChainComplex k)

lemma A_sumFin {r : ℕ} (m : ℕ) (F : Fin m → EndMap C₁ r) :
    Aop C₁ C₂ (sumFinEnd m F) = ∑ i, Aop C₁ C₂ (F i) := by
  apply cj_inj; rw [cj_A, Lift1_sumFin, map_sum]; simp only [cj_A]

lemma B_sumFin {s : ℕ} (m : ℕ) (F : Fin m → EndMap C₂ s) :
    Bop C₁ C₂ (sumFinEnd m F) = ∑ i, Bop C₁ C₂ (F i) := by
  apply cj_inj; rw [cj_B, Lift2_sumFin, map_sum]; simp only [cj_B]

lemma A_zsmul {r : ℕ} (c : ℤ) (f : EndMap C₁ r) : Aop C₁ C₂ (zsmulEnd c f) = c • Aop C₁ C₂ f := by
  apply cj_inj; rw [cj_A, Lift1_zsmul, map_zsmul, cj_A]

lemma B_zsmul {s : ℕ} (c : ℤ) (f : EndMap C₂ s) : Bop C₁ C₂ (zsmulEnd c f) = c • Bop C₁ C₂ f := by
  apply cj_inj; rw [cj_B, Lift2_zsmul, map_zsmul, cj_B]

lemma A_sub {r : ℕ} (f g : EndMap C₁ r) : Aop C₁ C₂ (subEnd f g) = Aop C₁ C₂ f - Aop C₁ C₂ g := by
  apply cj_inj; rw [cj_A, Lift1_sub, map_sub, cj_A, cj_A]

lemma B_sub {s : ℕ} (f g : EndMap C₂ s) : Bop C₁ C₂ (subEnd f g) = Bop C₁ C₂ f - Bop C₁ C₂ g := by
  apply cj_inj; rw [cj_B, Lift2_sub, map_sub, cj_B, cj_B]

lemma A_cast {r₁ r₂ : ℕ} (h : r₁ = r₂) (f : EndMap C₁ r₁) : Aop C₁ C₂ (castEnd h f) = Aop C₁ C₂ f := by
  subst h; rfl

lemma B_cast {r₁ r₂ : ℕ} (h : r₁ = r₂) (f : EndMap C₂ r₁) : Bop C₁ C₂ (castEnd h f) = Bop C₁ C₂ f := by
  subst h; rfl

variable (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂)

def Xl (l : List G) : EC (TC C₁ C₂) := Aop C₁ C₂ (h₁.act (l.length - 1) (fun j => l.getD j.1 1))
def Yl (l : List G) : EC (TC C₁ C₂) := Bop C₁ C₂ (h₂.act (l.length - 1) (fun j => l.getD j.1 1))

lemma Xl_ofFn {n : ℕ} (g : Fin (n + 1) → G) : Xl C₁ C₂ h₁ (List.ofFn g) = Aop C₁ C₂ (h₁.act n g) := by
  unfold Xl
  have key : ∀ a (ha : a = n), Aop C₁ C₂ (h₁.act a (fun j : Fin (a + 1) => (List.ofFn g).getD j.1 1)) =
      Aop C₁ C₂ (h₁.act n g) := by
    intro a ha; subst ha
    congr 2; funext j; exact getD_ofFn g 1 j
  exact key _ (by simp)

lemma Yl_ofFn {n : ℕ} (g : Fin (n + 1) → G) : Yl C₁ C₂ h₂ (List.ofFn g) = Bop C₁ C₂ (h₂.act n g) := by
  unfold Yl
  have key : ∀ a (ha : a = n), Bop C₁ C₂ (h₂.act a (fun j : Fin (a + 1) => (List.ofFn g).getD j.1 1)) =
      Bop C₁ C₂ (h₂.act n g) := by
    intro a ha; subst ha
    congr 2; funext j; exact getD_ofFn g 1 j
  exact key _ (by simp)

lemma Xl_sig (l : List G) (_ : l ≠ []) :
    sig (TC C₁ C₂) (Xl C₁ C₂ h₁ l) = (sg (l.length - 1) : ℤ) • Xl C₁ C₂ h₁ l := by
  unfold Xl Aop; rw [sig_iota]; rfl

lemma Yl_sig (l : List G) (_ : l ≠ []) :
    sig (TC C₁ C₂) (Yl C₁ C₂ h₂ l) = (sg (l.length - 1) : ℤ) • Yl C₁ C₂ h₂ l := by
  unfold Yl Bop; rw [sig_iota]; congr 2; simp

lemma Xl_D (l : List G) (hl : l ≠ []) :
    Dm (TC C₁ C₂) (Xl C₁ C₂ h₁ l) =
      Bd (Ph (Xl C₁ C₂ h₁) [] l) (List.replicate (l.length - 1) Lt.e) := by
  obtain ⟨n, g, rfl⟩ := exists_ofFn l hl
  rw [Xl_ofFn, List.length_ofFn, Nat.add_sub_cancel]
  rcases n with _ | n
  · rw [A_chain C₁ C₂ _ (h₁.act_zero_chainMap g)]; rfl
  · rw [A_D, h₁.act_diff n g,
      rhs_expand C₁ (fun r f => Aop C₁ C₂ f) (fun r m F => A_sumFin C₁ C₂ m F)
        (fun r c f => A_zsmul C₁ C₂ c f) (fun r f g => A_sub C₁ C₂ f g)
        (fun r₁ r₂ h f => A_cast C₁ C₂ h f) (fun r s f g => (A_mul C₁ C₂ f g).symm),
      list_rhs]
    apply Finset.sum_congr rfl; intro i _
    rw [Xl_ofFn, Xl_ofFn, Xl_ofFn]

lemma Yl_D (l : List G) (hl : l ≠ []) :
    Dm (TC C₁ C₂) (Yl C₁ C₂ h₂ l) =
      Bd (Ph (Yl C₁ C₂ h₂) [] l) (List.replicate (l.length - 1) Lt.e) := by
  obtain ⟨n, g, rfl⟩ := exists_ofFn l hl
  rw [Yl_ofFn, List.length_ofFn, Nat.add_sub_cancel]
  rcases n with _ | n
  · rw [B_chain C₁ C₂ _ (h₂.act_zero_chainMap g)]; rfl
  · rw [B_D, h₂.act_diff n g,
      rhs_expand C₂ (fun r f => Bop C₁ C₂ f) (fun r m F => B_sumFin C₁ C₂ m F)
        (fun r c f => B_zsmul C₁ C₂ c f) (fun r f g => B_sub C₁ C₂ f g)
        (fun r₁ r₂ h f => B_cast C₁ C₂ h f) (fun r s f g => (B_mul C₁ C₂ f g).symm),
      list_rhs]
    apply Finset.sum_congr rfl; intro i _
    rw [Yl_ofFn, Yl_ofFn, Yl_ofFn]

lemma XY_comm (l l' : List G) (_ : l ≠ []) (_ : l' ≠ []) :
    Yl C₁ C₂ h₂ l' * Xl C₁ C₂ h₁ l =
      (sg ((l'.length - 1) * (l.length - 1)) : ℤ) • (Xl C₁ C₂ h₁ l * Yl C₁ C₂ h₂ l') := by
  unfold Xl Yl; rw [BA_comm, mul_comm (l'.length - 1)]

lemma Xl_mem (l : List G) (_ : l ≠ []) : Xl C₁ C₂ h₁ l ∈ SH (TC C₁ C₂) (l.length - 1) :=
  iota_mem (TC C₁ C₂) _

lemma Yl_mem (l : List G) (_ : l ≠ []) : Yl C₁ C₂ h₂ l ∈ SH (TC C₁ C₂) (l.length - 1) :=
  SH_cast (TC C₁ C₂) (zero_add _) (iota_mem (TC C₁ C₂) _)

theorem Hr_D' (g : List G) (n : ℕ) (hg : g.length = n + 1) :
    Dm (TC C₁ C₂) (Hr (Xl C₁ C₂ h₁) (Yl C₁ C₂ h₂) g) =
      Bd (Ph (Hr (Xl C₁ C₂ h₁) (Yl C₁ C₂ h₂)) [] g) (List.replicate n Lt.e) :=
  Hr_D (Xl C₁ C₂ h₁) (Yl C₁ C₂ h₂) (sig (TC C₁ C₂)) (Dm (TC C₁ C₂)) (Dm_mul (TC C₁ C₂))
    (Xl_sig C₁ C₂ h₁) (Yl_sig C₁ C₂ h₂) (Xl_D C₁ C₂ h₁) (Yl_D C₁ C₂ h₂) (XY_comm C₁ C₂ h₁ h₂) g n hg

lemma Hr_mem' {n : ℕ} (g : Fin (n + 1) → G) :
    Hr (Xl C₁ C₂ h₁) (Yl C₁ C₂ h₂) (List.ofFn g) ∈ SH (TC C₁ C₂) n :=
  Hr_mem (TC C₁ C₂) (Xl C₁ C₂ h₁) (Yl C₁ C₂ h₂) (Xl_mem C₁ C₂ h₁) (Yl_mem C₁ C₂ h₂) _ n (by simp)

def Hact : HomotopyCoherentAction k G (TC C₁ C₂) where
  act n g := piE (TC C₁ C₂) n (Hr (Xl C₁ C₂ h₁) (Yl C₁ C₂ h₂) (List.ofFn g))
  act_zero_chainMap g := chain_of_Dm _ _ (by
    rw [iota_piE _ (Hr_mem' C₁ C₂ h₁ h₂ g), Hr_D' C₁ C₂ h₁ h₂ _ 0 (by simp)]; rfl)
  act_diff n g := iota_inj _ _ _ (by
    rw [← Dm_iota, iota_piE _ (Hr_mem' C₁ C₂ h₁ h₂ g), Hr_D' C₁ C₂ h₁ h₂ _ (n + 1) (by simp),
      list_rhs,
      rhs_expand (TC C₁ C₂) (fun r f => iota (TC C₁ C₂) f) (fun r m F => iota_sumFin _ m F)
        (fun r c f => iota_zsmul _ c f) (fun r f g => iota_sub _ f g)
        (fun r₁ r₂ h f => iota_cast _ h f) (fun r s f g => iota_comp _ f g)]
    apply Finset.sum_congr rfl; intro i _
    rw [iota_piE _ (Hr_mem' C₁ C₂ h₁ h₂ _), iota_piE _ (Hr_mem' C₁ C₂ h₁ h₂ _),
      iota_piE _ (Hr_mem' C₁ C₂ h₁ h₂ _)])

lemma iota_Hact {n : ℕ} (g : Fin (n + 1) → G) :
    iota (TC C₁ C₂) ((Hact C₁ C₂ h₁ h₂).act n g) = Hr (Xl C₁ C₂ h₁) (Yl C₁ C₂ h₂) (List.ofFn g) :=
  iota_piE _ (Hr_mem' C₁ C₂ h₁ h₂ g)

lemma Hact_zero (g : Fin 1 → G) :
    (Hact C₁ C₂ h₁ h₂).act 0 g = tensorEndMap (h₁.act 0 g) (h₂.act 0 g) := by
  apply iota_inj
  rw [iota_Hact, Hr_eq _ _ _ 0 (by simp), ← AB_TEM]
  show Ph _ [] _ [] * Ph _ [] _ [] = _
  rw [Ph_nil, Ph_nil, List.nil_append, Xl_ofFn, Yl_ofFn]

lemma Hact_one (g : Fin 2 → G) :
    (Hact C₁ C₂ h₁ h₂).act 1 g =
          addEnd
            (castEnd (by omega : 1 + (0 + 0) = 1)
              (tensorEndMap (h₁.act 1 g)
                (compEnd (h₂.act 0 (leftTuple 0 g)) (h₂.act 0 (rightTuple 0 g)))))
            (castEnd (by omega : 0 + 1 = 1)
              (tensorEndMap (h₁.act 0 (mergeTuple 0 g)) (h₂.act 1 g))) := by
  apply iota_inj
  rw [iota_Hact, Hr_eq _ _ _ 1 (by simp), iota_add, iota_cast, iota_cast, ← AB_TEM, ← AB_TEM,
    ← B_mul]
  show Dl _ [Lt.e] = _
  simp only [Dl, edeg, sg_zero, one_smul]
  have e1 : Ph (Xl C₁ C₂ h₁) [] (List.ofFn g) [Lt.e] = Xl C₁ C₂ h₁ (List.ofFn g) :=
    Ph_rep _ _ 1 (by simp)
  have e2 : Ph (Yl C₁ C₂ h₂) [] (List.ofFn g) [Lt.e] = Yl C₁ C₂ h₂ (List.ofFn g) :=
    Ph_rep _ _ 1 (by simp)
  have e3 : Ph (Xl C₁ C₂ h₁) [] (List.ofFn g) [Lt.z] =
      Xl C₁ C₂ h₁ (List.ofFn (mergeTuple 0 g)) := by
    have := Ph_Z (Xl C₁ C₂ h₁) 0 [] (List.ofFn g) [] (by simp) (by simp)
    show Ph _ [] _ (insAt 0 Lt.z []) = _
    rw [this, mergeL_ofFn 0 0 (by omega), Ph_nil, List.nil_append]; rfl
  have e4 : Ph (Yl C₁ C₂ h₂) [] (List.ofFn g) [Lt.o] =
      Yl C₁ C₂ h₂ (List.ofFn (leftTuple 0 g)) * Yl C₁ C₂ h₂ (List.ofFn (rightTuple 0 g)) := by
    have := Ph_O (Yl C₁ C₂ h₂) 0 [] (List.ofFn g) [] (by simp) (by simp)
    show Ph _ [] _ (insAt 0 Lt.o []) = _
    rw [this]
    show Ph _ [] (List.take ((0 : Fin 1).1 + 1) (List.ofFn g)) [] *
      Ph _ [] (List.drop ((0 : Fin 1).1 + 1) (List.ofFn g)) [] = _
    rw [take_ofFn' g 0, drop_ofFn' g 0, Ph_nil, Ph_nil, List.nil_append, List.nil_append]
  rw [e1, e2, e3, e4, Xl_ofFn, Xl_ofFn, Yl_ofFn, Yl_ofFn, Yl_ofFn]; rfl

end assemble

end OMAh390

namespace OMAh390
open OMA.S_mo_390211
open scoped TensorProduct

section final
variable {k G : Type} [CommRing k] [Group G] (C₁ C₂ : NonNegChainComplex k)
  (h₁ : HomotopyCoherentAction k G C₁) (h₂ : HomotopyCoherentAction k G C₂)

lemma Hact_norm (N1 : IsNormalizedHCA h₁) (N2 : IsNormalizedHCA h₂) :
    IsNormalizedHCA (Hact C₁ C₂ h₁ h₂) := by
  constructor
  · rw [Hact_zero, N1.1, N2.1]
    apply iota_inj
    rw [← AB_TEM, A_id, B_id, mul_one, iota_id]
  · rintro n g ⟨j, hj⟩
    apply iota_inj
    rw [iota_Hact, iota_zero]
    apply Hr_norm
    · intro l hl2 h1
      obtain ⟨m, g', rfl⟩ := exists_ofFn l (by rintro rfl; simp at hl2)
      rw [Xl_ofFn]
      rcases m with _ | m
      · simp at hl2
      · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h1
        rw [N1.2 m g' ⟨i, hi⟩, A_zero]
    · intro l hl2 h1
      obtain ⟨m, g', rfl⟩ := exists_ofFn l (by rintro rfl; simp at hl2)
      rw [Yl_ofFn]
      rcases m with _ | m
      · simp at hl2
      · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h1
        rw [N2.2 m g' ⟨i, hi⟩, B_zero]
    · simp
    · exact List.mem_ofFn.mpr ⟨j, hj⟩

end final

section homol
variable {k G : Type} [CommRing k] [Group G] (C : NonNegChainComplex k)

lemma dC_apply (x : Vt C) (j : ℕ) : dC C x j = C.d j (x (j + 1)) := rfl

lemma hca_E (h : HomotopyCoherentAction k G C) (g₁ g₂ : G) :
    iota C (h.act 0 (fun _ => g₁ * g₂)) - iota C (h.act 0 (fun _ => g₁)) * iota C (h.act 0 (fun _ => g₂)) =
      Dm C (iota C (h.act 1 (fun i : Fin 2 => if i.1 = 0 then g₁ else g₂))) := by
  rw [Dm_iota, h.act_diff 0,
    rhs_expand C (fun r f => iota C f) (fun r m F => iota_sumFin C m F)
      (fun r c f => iota_zsmul C c f) (fun r f g => iota_sub C f g)
      (fun r₁ r₂ hh f => iota_cast C hh f) (fun r s f g => iota_comp C f g), Fin.sum_univ_one]
  have hm : mergeTuple (0 : Fin 1) (fun i : Fin 2 => if i.1 = 0 then g₁ else g₂) = fun _ => g₁ * g₂ := by
    funext j; simp [mergeTuple]
  have hl : leftTuple (0 : Fin 1) (fun i : Fin 2 => if i.1 = 0 then g₁ else g₂) = fun _ => g₁ := by
    funext j; simp [leftTuple]
  have hr : rightTuple (0 : Fin 1) (fun i : Fin 2 => if i.1 = 0 then g₁ else g₂) = fun _ => g₂ := by
    funext j; simp [rightTuple]
  rw [hm, hl, hr]
  simp only [Fin.val_zero, sg_zero, one_smul]

lemma hca_pt (h : HomotopyCoherentAction k G C) (g₁ g₂ : G) (m : ℕ) (x : CycleSub C m) :
    (h.act 0 (fun _ => g₁ * g₂) m x.1 : C.obj m) - h.act 0 (fun _ => g₁) m (h.act 0 (fun _ => g₂) m x.1) =
      C.d m (h.act 1 (fun i : Fin 2 => if i.1 = 0 then g₁ else g₂) m x.1) := by
  have E := congrFun (LinearMap.congr_fun (hca_E C h g₁ g₂) (Pi.single m x.1)) m
  rw [Dm_apply, sig_iota] at E
  simp only [LinearMap.sub_apply, Pi.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Pi.smul_apply] at E
  rw [dC_apply] at E
  rw [iota_apply_eq C _ _ m m rfl, iota_apply_eq C _ _ m m rfl, iota_apply_eq C _ _ m m rfl,
    iota_apply_eq C _ _ m (m + 1) rfl] at E
  have hz : iota C (h.act 1 (fun i : Fin 2 => if i.1 = 0 then g₁ else g₂)) (dC C (Pi.single m x.1)) m = 0 := by
    rcases m with _ | m
    · exact iota_apply_lt C _ _ 0 (by omega)
    · rw [iota_apply_eq C _ _ m (m + 1) (by omega)]
      have hx : C.d m x.1 = 0 := x.2
      change castObj C _ (h.act 1 _ m (C.d m (Pi.single (m + 1) x.1 (m + 1)))) = 0
      rw [Pi.single_eq_same, hx, map_zero, map_zero]
  rw [hz, smul_zero, sub_zero, Pi.single_eq_same] at E
  exact E

lemma ind_mk (f : EndMap C 0) (hf : IsChainMap f) (m : ℕ) (x : CycleSub C m) :
    inducedHomology f hf m (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f m x.1, by
        cases m with
        | zero => trivial
        | succ n =>
          show C.d n (f (n + 1) x.1) = 0
          rw [hf n x.1]
          have hx : C.d n x.1 = 0 := x.2
          rw [hx, map_zero]⟩ := rfl

lemma hca_mul (h : HomotopyCoherentAction k G C) (g₁ g₂ : G) (m : ℕ) :
    inducedHomology (h.act 0 (fun _ => g₁ * g₂)) (h.act_zero_chainMap _) m =
      (inducedHomology (h.act 0 (fun _ => g₁)) (h.act_zero_chainMap _) m).comp
        (inducedHomology (h.act 0 (fun _ => g₂)) (h.act_zero_chainMap _) m) := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext; intro x
  change inducedHomology _ (h.act_zero_chainMap _) m (Submodule.Quotient.mk x) =
    inducedHomology _ (h.act_zero_chainMap _) m
      (inducedHomology _ (h.act_zero_chainMap _) m (Submodule.Quotient.mk x))
  rw [ind_mk, ind_mk, ind_mk]
  apply (Submodule.Quotient.eq _).mpr
  exact ⟨h.act 1 (fun i : Fin 2 => if i.1 = 0 then g₁ else g₂) m x.1,
    Subtype.ext (hca_pt C h g₁ g₂ m x).symm⟩

end homol

end OMAh390

namespace OMAh390
open OMA.S_mo_390211
open scoped TensorProduct

section kun
variable {k G : Type} [CommRing k] [Group G] (C₁ C₂ : NonNegChainComplex k)

lemma ind_congr {C : NonNegChainComplex k} (f f' : EndMap C 0) (hf : IsChainMap f) (hf' : IsChainMap f')
    (e : f = f') (m : ℕ) : inducedHomology f hf m = inducedHomology f' hf' m := by
  subst e; rfl

def compTo (m i : ℕ) (hi : i < m + 1) : TensorObj C₁ C₂ m →ₗ[k] C₁.obj i ⊗[k] C₂.obj (m - i) :=
  LinearMap.proj (R := k) (φ := fun j : Fin (m + 1) => C₁.obj j.1 ⊗[k] C₂.obj (m - j.1)) ⟨i, hi⟩

lemma tensorEmbed_def (p q j : ℕ) (hj : j < p + q + 1) (z : C₁.obj p ⊗[k] C₂.obj q) :
    compTo C₁ C₂ (p + q) j hj (tensorEmbed C₁ C₂ p q z) = if h : j = p then
      TensorProduct.map (castObj C₁ h.symm).toLinearMap
        (castObj C₂ (by omega : q = p + q - j)).toLinearMap z else 0 := rfl

lemma TEM_embed (a : EndMap C₁ 0) (b : EndMap C₂ 0) (p q : ℕ) (x : C₁.obj p) (y : C₂.obj q) :
    tensorEndMap a b (p + q) (tensorEmbed C₁ C₂ p q (x ⊗ₜ y)) =
      tensorEmbed C₁ C₂ p q (a p x ⊗ₜ b q y) := by
  funext j
  obtain ⟨j, hj⟩ := j
  change compT C₁ C₂ (p + q + (0 + 0)) j hj
      (tensorEndMap a b (p + q) (tensorEmbed C₁ C₂ p q (x ⊗ₜ y))) =
    compT C₁ C₂ (p + q) j hj (tensorEmbed C₁ C₂ p q (a p x ⊗ₜ b q y))
  refine (TEM_apply_eq C₁ C₂ a b (p + q) _ j hj j rfl (by omega)).trans ?_
  change signPow (0 * j) • TensorProduct.map _ _
      (compTo C₁ C₂ (p + q) j _ (tensorEmbed C₁ C₂ p q (x ⊗ₜ y))) =
    compTo C₁ C₂ (p + q) j hj (tensorEmbed C₁ C₂ p q (a p x ⊗ₜ b q y))
  rw [tensorEmbed_def, tensorEmbed_def]
  split_ifs with hjp
  · subst hjp
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe, zero_mul,
      signPow_eq, sg_zero, one_smul]
    congr 1
    exact (castObj_dep' C₂ b _ y _ _).symm
  · simp

lemma kun_nat (a : EndMap C₁ 0) (b : EndMap C₂ 0) (ha : IsChainMap a) (hb : IsChainMap b)
    (hab : IsChainMap (tensorEndMap a b)) (p q : ℕ) :
    (inducedHomology (tensorEndMap a b) hab (p + q)).comp (kunnethMap C₁ C₂ p q) =
      (kunnethMap C₁ C₂ p q).comp (TensorProduct.map (inducedHomology a ha p) (inducedHomology b hb q)) := by
  apply TensorProduct.ext'
  intro X Y
  refine Submodule.Quotient.induction_on _ X (fun x => ?_)
  refine Submodule.Quotient.induction_on _ Y (fun y => ?_)
  change inducedHomology _ hab (p + q) (kunnethCycleBil C₁ C₂ p q x y) =
    kunnethMap C₁ C₂ p q (inducedHomology a ha p (Submodule.Quotient.mk x) ⊗ₜ
      inducedHomology b hb q (Submodule.Quotient.mk y))
  rw [ind_mk, ind_mk]
  change inducedHomology _ hab (p + q)
      (Submodule.Quotient.mk ⟨tensorEmbed C₁ C₂ p q (x.1 ⊗ₜ y.1), _⟩) =
    Submodule.Quotient.mk ⟨tensorEmbed C₁ C₂ p q (a p x.1 ⊗ₜ b q y.1), _⟩
  rw [ind_mk]
  congr 1
  apply Subtype.ext
  exact TEM_embed C₁ C₂ a b p q x.1 y.1

theorem sol_aux : type_of% @OMA.S_mo_390211.main := by
  intro k G _ _ C₁ C₂ h₁ h₂
  refine ⟨Hact C₁ C₂ h₁ h₂, Hact_zero C₁ C₂ h₁ h₂, Hact_one C₁ C₂ h₁ h₂, Hact_norm C₁ C₂ h₁ h₂, ?_,
    fun g₁ g₂ m => hca_mul _ _ g₁ g₂ m⟩
  intro g p q
  have hab : IsChainMap (tensorEndMap (h₁.act 0 (fun _ => g)) (h₂.act 0 (fun _ => g))) :=
    Hact_zero C₁ C₂ h₁ h₂ (fun _ => g) ▸ (Hact C₁ C₂ h₁ h₂).act_zero_chainMap _
  rw [ind_congr _ _ _ hab (Hact_zero C₁ C₂ h₁ h₂ _)]
  exact kun_nat C₁ C₂ _ _ _ _ hab p q

end kun

end OMAh390

theorem OMA.solution : type_of% @OMA.S_mo_390211.main := OMAh390.sol_aux
