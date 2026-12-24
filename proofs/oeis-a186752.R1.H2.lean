import OMAReductions.R_oeis_a186752_R1
import Mathlib

/-!
# Constructing a short reversal word

Concord group, construction by Codex d6d80914.
We alternate sweeps across two balanced blocks. Each left or right
rotation costs one, as does each swap of the first two entries.
-/

namespace OMA.S_oeis_a186752

namespace Snake

variable {α : Type}

inductive Walk : List α → List α → ℕ → Prop where
  | stay (x : List α) : Walk x x 0
  | turn (x : List α) (n : ℕ) : Walk x (x.rotate n) n
  | back (x : List α) (n : ℕ) : Walk (x.rotate n) x n
  | swap (a b : α) (t : List α) : Walk (a::b::t) (b::a::t) 1
  | chain {x y z : List α} {n k : ℕ} : Walk x y n → Walk y z k → Walk x z (n+k)

theorem Walk.symm {x y : List α} {n : ℕ} (h : Walk x y n) : Walk y x n := by
  induction h with
  | stay x => exact .stay x
  | turn x n => exact .back x n
  | back x n => exact .turn x n
  | swap a b t => exact .swap b a t
  | chain _ _ u v => rw [Nat.add_comm]; exact v.chain u

theorem Walk.left (a : α) (l : List α) : Walk (a::l) (l++[a]) 1 := by
  simpa [List.rotate_cons_succ] using Walk.turn (a::l) 1

theorem sweep (a : α) (l t : List α) :
    Walk (a :: (l ++ t)) (a :: (t ++ l)) (2*l.length) := by
  induction l generalizing t with
  | nil => simpa using Walk.stay (a::t)
  | cons b l ih =>
    have h := (Walk.swap a b (l++t)).chain (Walk.left b (a::(l++t)))
    simp only [List.cons_append, List.append_assoc] at h
    simpa [List.append_assoc, Nat.mul_succ, Nat.add_comm] using h.chain (ih (t++[b]))

theorem shuttle (a b : α) (l t : List α) :
    Walk (a :: (l ++ b::t)) (b :: (l ++ a::t)) (4*l.length + 1) := by
  have h := sweep a l (b::t)
  have g := sweep b l (a::t)
  simp only [List.cons_append] at h g
  rw [show 4*l.length + 1 = (2*l.length + 1) + 2*l.length by omega]
  exact (h.chain (.swap a b (t ++ l))).chain g.symm

def offset (s : ℕ) := (s-2)/2
def cost (s : ℕ) := s*(s-1)-1

theorem snake (l t : List α) (hl : 2 ≤ l.length) :
    Walk (l++t) ((l.reverse++t).rotate (offset l.length)) (cost l.length) := by
  induction l using List.bidirectionalRec generalizing t with
  | nil => simp at hl
  | singleton a => simp at hl
  | cons_append a l b ih =>
    have h := shuttle a b l t
    simp only [List.cons_append, List.append_assoc, List.nil_append, List.reverse_cons,
      List.reverse_append, List.reverse_nil, List.length_cons, List.length_append,
      List.length_nil]
    by_cases h2 : 2 ≤ l.length
    · have h' := (h.chain (Walk.left b (l ++ a::t)))
      simp only [List.append_assoc, List.cons_append] at h'
      rw [show offset (l.length+1+1) = offset l.length + 1 by unfold offset; omega,
        List.rotate_cons_succ, List.append_assoc, List.cons_append,
        show cost (l.length+1+1) = (4*l.length+1+1)+cost l.length by
          unfold cost
          have e := Nat.sub_add_cancel (by omega : 1 ≤ l.length)
          have hh := Nat.mul_le_mul h2 (by omega : 1 ≤ l.length-1)
          have es := congrArg (fun z : ℕ => l.length*z) e
          rw [Nat.mul_add, Nat.mul_one] at es
          rw [Nat.add_sub_cancel]
          have hc := Nat.sub_add_cancel (by omega : 1 ≤ l.length * (l.length-1))
          have hd := Nat.sub_add_cancel (show 1 ≤ (l.length+1+1)*(l.length+1) by nlinarith)
          nlinarith]
      exact h'.chain (ih (a::(t++[b])) h2)
    · match l with
      | [] => simpa [offset,cost] using h
      | [z] => simpa [offset,cost] using h
      | _::_::_ => simp at h2


theorem both (l t : List α) (hl : 2 ≤ l.length) (ht : 2 ≤ t.length) :
    Walk (l++t) (l++t).reverse
      (cost l.length + (l.length - offset l.length) + cost t.length + offset t.length) := by
  have h := (snake l t hl).chain
    (Walk.turn ((l.reverse++t).rotate (offset l.length)) (l.length - offset l.length))
  rw [List.rotate_rotate, Nat.add_sub_of_le (by unfold offset; omega : offset l.length ≤ l.length),
    show (l.reverse++t).rotate l.length = t++l.reverse by simpa using List.rotate_append_length_eq l.reverse t] at h
  rw [List.reverse_append]
  simpa only [List.length_reverse] using (h.chain (snake t l.reverse ht)).chain
    (Walk.back (t.reverse++l.reverse) (offset t.length))

theorem split_length (n : ℕ) (hn : 4 ≤ n) :
    ∃ i j : ℕ, 2 ≤ i ∧ 2 ≤ j ∧ i+j = n ∧
      2 * (cost i + (i - offset i) + cost j + offset j + 2) = n*(n-1) := by
  suffices hh : ∀ i j : ℕ, 2 ≤ i → 2 ≤ j → i+j=n → i ≤ j+1 → j ≤ i+1 →
    i - offset i + offset j = n/2 →
    2 * (cost i + (i - offset i) + cost j + offset j + 2) = n*(n-1) by
    rcases le_total (n/2 - offset (n/2) + offset (n - n/2)) (n/2) with h | h
    · exact ⟨n/2,n-n/2,by omega,by omega,by omega,hh _ _ (by omega) (by omega)
        (by omega) (by omega) (by omega) (by unfold offset at *; omega)⟩
    · by_cases he : n/2 - offset (n/2) + offset (n - n/2) = n/2
      · exact ⟨n/2,n-n/2,by omega,by omega,by omega,hh _ _ (by omega) (by omega)
          (by omega) (by omega) (by omega) he⟩
      exact ⟨n-n/2,n/2,by omega,by omega,by omega,hh _ _ (by omega) (by omega)
        (by omega) (by omega) (by omega) (by unfold offset at *; omega)⟩
  intro i j hi hj hij hi' hj' he
  have hc (k : ℕ) (hk : 2 ≤ k) : cost k + 1 + k = k*k := by
    have hh := Nat.mul_le_mul hk (by omega : 1 ≤ k-1)
    unfold cost
    rw [Nat.sub_add_cancel (by omega), ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hn' : n*(n-1)+n = n*n := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have he' : i*i+j*j+2*(n/2) = 2*i*j+n := by
    rcases show i=j ∨ i=j+1 ∨ j=i+1 by omega with h|h|h
    · nlinarith [show n/2 = j by omega]
    · nlinarith [show n/2 = j by omega]
    · nlinarith [show n/2 = i by omega]
  nlinarith only [hc i hi,hc j hj,hn',he',he,hij,congrArg (fun z : ℕ => z*z) hij]

abbrev P (m : ℕ) := Equiv.Perm (Fin (m+2))
def row {m : ℕ} (p : P m) := List.ofFn p

theorem row_left {m : ℕ} (p : P m) (k : ℕ) :
    row (p * finRotate (m+2)^k) = (row p).rotate k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← List.rotate_rotate, ← ih]
    generalize p * finRotate (m+2)^k = q
    unfold row
    apply List.ext_getElem
    · simp
    intro i hi hj
    rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn, Equiv.Perm.mul_apply, finRotate_apply]
    apply congrArg q
    apply Fin.ext
    rw [Fin.val_add]
    simp

theorem row_swap {m : ℕ} (p : P m) (a b : Fin (m+2)) (t : List (Fin (m+2)))
    (e : row p = a :: b :: t) :
    row (p * Equiv.swap 0 1) = b :: a :: t := by
  unfold row at *
  rw [List.ofFn_succ, List.ofFn_succ] at e ⊢
  simp only [List.cons.injEq] at e ⊢
  obtain ⟨rfl,rfl,rfl⟩ := e
  refine ⟨by simp, by simp, ?_⟩
  apply congrArg List.ofFn
  funext i
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne]
  · intro h
    have := congrArg Fin.val h
    simp at this
  · intro h
    have := congrArg Fin.val h
    simp at this

theorem walk_word {m : ℕ} {x y : List (Fin (m+2))} {k : ℕ} (h : Walk x y k)
    (p : P m) (hp : row p = x) :
    ∃ w : List (P m), w.length = k ∧ (∀ r ∈ w, r ∈ gens m) ∧ row (p * w.prod) = y := by
  induction h generalizing p with
  | stay l => exact ⟨[], rfl, by simp, by simpa using hp⟩
  | turn l n =>
    refine ⟨List.replicate n (finRotate (m+2)), by simp, ?_, ?_⟩
    · intro r hr
      rw [(List.mem_replicate.mp hr).2]
      simp [gens]
    · rw [List.prod_replicate, row_left, hp]
  | back l n =>
    refine ⟨List.replicate n (finRotate (m+2))⁻¹, by simp, ?_, ?_⟩
    · intro r hr
      rw [(List.mem_replicate.mp hr).2]
      simp [gens]
    · apply List.rotate_injective n
      simp only [← row_left, List.prod_replicate, inv_pow, inv_mul_cancel_right, hp]
  | swap a b t => exact ⟨[Equiv.swap 0 1], by simp, by simp [gens], by
      simpa using row_swap p a b t hp⟩
  | chain _ _ ih ih' =>
    obtain ⟨u,hu,gu,eu⟩ := ih p hp
    obtain ⟨v,hv,gv,ev⟩ := ih' _ eu
    refine ⟨u ++ v, by simp [hu,hv], ?_, by simpa [mul_assoc] using ev⟩
    intro r hr
    exact (List.mem_append.mp hr).elim (gu r) (gv r)

theorem row_rev (m : ℕ) : row (Fin.revPerm : P m) = (row (1 : P m)).reverse := by
  unfold row
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn, Fin.revPerm_apply]
  apply Fin.ext
  simp [Fin.rev]

theorem upperWord (m : ℕ) (hm : 2 ≤ m) :
    ∃ w : List (P m), (∀ r ∈ w, r ∈ gens m) ∧ w.prod = Fin.revPerm ∧
      2 * (w.length+2) = (m+2)*(m+1) := by
  obtain ⟨i,j,hi,hj,hij,he⟩ := split_length (m+2) (by omega)
  let L := row (1 : P m)
  have hl : L.length = m+2 := by simp [L,row]
  have h1 : (L.take i).length = i := by rw [List.length_take, hl, min_eq_left (by omega)]
  have h2 : (L.drop i).length = j := by rw [List.length_drop, hl]; omega
  have hw := both (L.take i) (L.drop i) (h1.symm ▸ hi) (h2.symm ▸ hj)
  rw [List.take_append_drop, h1, h2] at hw
  obtain ⟨w,hw,gw,ew⟩ := walk_word hw 1 rfl
  rw [one_mul, show L = row (1 : P m) from rfl, ← row_rev] at ew
  have eq : w.prod = Fin.revPerm := by
    exact Equiv.ext (congrFun (List.ofFn_injective ew))
  rw [show m + 2 - 1 = m+1 by omega] at he
  exact ⟨w,gw,eq,hw.symm ▸ he⟩

theorem upper (m : ℕ) (hm : 2 ≤ m) : 2 * (a m + 2) ≤ (m+2)*(m+1) := by
  obtain ⟨w,gw,eq,he⟩ := upperWord m hm
  have ha : a m ≤ w.length := Nat.sInf_le ⟨w,rfl,gw,eq⟩
  omega

end Snake

end OMA.S_oeis_a186752

theorem OMA.solution : OMA.R_oeis_a186752_R1.H2 :=
  OMA.S_oeis_a186752.Snake.upper
