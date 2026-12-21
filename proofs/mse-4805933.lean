import OMAStatements.S_mse_4805933
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Source: https://math.stackexchange.com/questions/4805933
-- Credit: @PianothShaveck
-- Crux. A fixed polynomial recurrence amplifies the previous maximum by
-- only a polynomial factor. Even bipartite graphs already beat that
-- envelope after paying for every possible relabeling.

namespace GraphBarrier
open OMA.S_mse_4805933 Polynomial

lemma coeffBound (P : Polynomial ℤ) : ∃ d : ℕ, ∀ n : ℕ,
    (P.eval (n : ℤ)).natAbs ≤ (n+2)^d := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hq
    refine ⟨max i j + 1, fun n => ?_⟩
    rw [eval_add,pow_succ]
    have h₁ := (hi n).trans (Nat.pow_le_pow_right (by omega) (le_max_left i j))
    have h₂ := (hj n).trans (Nat.pow_le_pow_right (by omega) (le_max_right i j))
    exact (Int.natAbs_add_le _ _).trans (by
      rw [Nat.mul_add, Nat.mul_two]
      omega)
  | monomial i b =>
    refine ⟨b.natAbs+i,fun n => ?_⟩
    rw [eval_monomial,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)

lemma lab (n : ℕ) : Nat.card (SimpleGraph (Fin n)) ≤ graphs n * n^n := by
  classical
  let f (z : Quotient (iso n) × Equiv.Perm (Fin n)) :=
    (Quotient.out z.1).comap z.2
  have hf : Function.Surjective f := by
    intro G
    let q := Quotient.mk (iso n) G
    have h : Nonempty (G ≃g q.out) := @Quotient.exact _ (iso n) G q.out (Quotient.out_eq q).symm
    obtain ⟨e⟩ := h
    refine ⟨(q,e.toEquiv),?_⟩
    ext x y
    exact e.map_rel_iff
  have bound : Nat.card (Equiv.Perm (Fin n)) ≤ n^n := by
    have t := Nat.card_le_card_of_injective (fun e : Equiv.Perm (Fin n) => (e : Fin n → Fin n))
      (fun _ _ h => Equiv.ext (congrFun h))
    simpa [Nat.card_fun] using t
  have h := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_prod] at h
  exact h.trans (Nat.mul_le_mul_left _ bound)

def bip (m : ℕ) (a : Fin m → Fin m → Bool) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v := match u,v with
    | .inl i, .inr j => a i j = true
    | .inr j, .inl i => a i j = true
    | _,_ => False
  symm := by constructor; intro x y; cases x <;> cases y <;> exact id
  loopless := by constructor; intro x; cases x <;> exact id

lemma lower (m : ℕ) : 2^(m*m) ≤ graphs (m+m)*(m+m)^(m+m) := by
  let e : (Fin m ⊕ Fin m) ≃ Fin (m+m) := finSumFinEquiv
  let f (a : Fin m → Fin m → Bool) := (bip m a).comap e.symm
  have inj : Function.Injective f := by
    intro a b h
    funext i j
    have t := congrArg (fun G : SimpleGraph (Fin (m+m)) =>
      G.Adj (e (.inl i)) (e (.inr j))) h
    simp only [f,SimpleGraph.comap_adj,Equiv.symm_apply_apply] at t
    change (a i j = true) = (b i j = true) at t
    cases ea : a i j <;> cases eb : b i j <;> simp_all
  apply le_trans _ (lab _)
  have hc := Nat.card_le_card_of_injective f inj
  simpa [Nat.card_fun,← pow_mul] using hc

lemma triangle {k : ℕ} (a : Fin k → ℤ) (B : ℕ) (h : ∀ i, (a i).natAbs ≤ B) :
    (∑ i, a i).natAbs ≤ k*B := by
  suffices ∀ s : Finset (Fin k), (∑ i ∈ s, a i).natAbs ≤ s.card*B by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm _ B]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h i) ih)

lemma envelope (a : ℕ → ℕ) (ha : PRecursive a) :
    ∃ C d : ℕ, ∀ n, a n ≤ C*(n+2)^(d*n) := by
  obtain ⟨k,N,D,P,H⟩ := ha
  choose e he using fun i => coeffBound (P i)
  let r := Finset.univ.sup e
  let d := k + r
  let C := (Finset.range (N+k)).sup a
  refine ⟨C,d,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < N+k
    · exact (Finset.le_sup (f := a) (Finset.mem_range.mpr hm)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    by_cases hk : k = 0
    · subst k
      obtain ⟨hd,h⟩ := H m (by omega)
      simp [hd] at h
      simp [h]
    let n := m-k
    have mn : m = n+k := by omega
    obtain ⟨hd,h⟩ := H n (by omega)
    have h₁ : a m ≤ (∑ i : Fin k, (P i).eval (n : ℤ) * (a (n+i.val) : ℤ)).natAbs := by
      rw [← h,Int.natAbs_mul,Int.natAbs_natCast,← mn]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hd)
    let B := C * (m+2)^(d*(m-1))
    have step (i : Fin k) : ((P i).eval (n : ℤ) * (a (n+i.val) : ℤ)).natAbs ≤
        (m+2)^r * B := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      have hlt : n+i.val < m := by omega
      apply Nat.mul_le_mul
      · exact (he i n).trans ((Nat.pow_le_pow_left (by omega : n+2 ≤ m+2) _).trans
          (Nat.pow_le_pow_right (by omega) (Finset.le_sup (f := e) (Finset.mem_univ i))))
      · apply (ih (n+i.val) hlt).trans
        apply Nat.mul_le_mul_left
        exact (Nat.pow_le_pow_left (by omega : n+i.val+2 ≤ m+2) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left d (by omega)))
    apply (h₁.trans (triangle _ _ step)).trans
    have he' : k ≤ (m+2)^k :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
    apply (Nat.mul_le_mul_right _ he').trans
    rw [← mul_assoc,← pow_add]
    change (m+2)^d * (C * (m+2)^(d*(m-1))) ≤ _
    rw [mul_left_comm,← pow_add,Nat.add_comm d,← Nat.mul_succ, show (m-1).succ = m by omega]

lemma sq (k : ℕ) (h : 4 ≤ k) : k*k ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    nlinarith

lemma impossible : ¬ PRecursive graphs := by
  intro hg
  obtain ⟨C,d,h⟩ := envelope _ hg
  let k := 8*(C+d+1)
  let m := 2^k
  have hk : 4 ≤ k := by omega
  have hm : 0 < m := pow_pos (by decide) _
  have hx : 1 + (k+2)*d*2 + (k+2)*2 < m := by
    apply lt_of_lt_of_le _ (sq k hk)
    unfold k
    nlinarith
  have hc : C ≤ 2^m := by
    have e : k < m := Nat.lt_two_pow_self
    exact (show C ≤ m by omega).trans Nat.lt_two_pow_self.le
  have hn : m+m+2 ≤ 2^(k+2) := by
    rw [pow_add]
    change m+m+2 ≤ m*4
    omega
  have ha := (lower m).trans (Nat.mul_le_mul_right _ (h (m+m)))
  have hb : 2^(m*m) ≤ 2^m * (2^(k+2))^(d*(m+m)) * (2^(k+2))^(m+m) :=
    ha.trans (Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.pow_le_pow_left hn _))
      (Nat.pow_le_pow_left (by omega) _))
  rw [← pow_mul 2 (k+2),← pow_mul 2 (k+2),← pow_add 2 m,← pow_add 2 (_ + _) ((k+2)*(m+m))] at hb
  have ht := Nat.mul_lt_mul_of_pos_right hx hm
  have hh : m + (k+2)*(d*(m+m)) + (k+2)*(m+m) < m*m := by linarith
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hh).not_ge hb

end GraphBarrier

theorem OMA.solution : type_of% @OMA.S_mse_4805933.main :=
  ⟨GraphBarrier.envelope,GraphBarrier.impossible⟩
