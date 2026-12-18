import OMAStatements.S_mo_308001

open OMA.S_mo_308001
open Matrix

namespace OMA.P_mo_308001

variable {N : ℕ}
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

lemma tr_ac {T : Fin (N^2-1) → Mat N} (h : IsGenerators N T) (a b : Fin (N^2-1)) :
    (acomm (T a) (T b)).trace = delta a b := by
  rw [acomm, trace_add, trace_mul_comm (T b) (T a), h.2.2.1]
  ring

lemma dcyc {T : Fin (N^2-1) → Mat N} (a b c : Fin (N^2-1)) :
    d T a b c = d T b c a := by
  unfold d acomm
  simp only [add_mul, trace_add]
  rw [trace_mul_cycle (T a) (T b) (T c), trace_mul_cycle (T b) (T a) (T c),
      trace_mul_cycle (T c) (T a) (T b)]

lemma expand {T : Fin (N^2-1) → Mat N} (h : IsGenerators N T)
    (a b : Fin (N^2-1)) :
    acomm (T a) (T b) = (delta a b / N) • (1 : Mat N) + ∑ c, d T a b c • T c := by
  classical
  have hn : (N : ℂ) ≠ 0 := by
    have : N ≠ 0 := by intro e; subst N; exact Fin.elim0 a
    exact_mod_cast this
  let X := acomm (T a) (T b) - (delta a b / N) • (1 : Mat N)
  have hh : X.IsHermitian := by
    apply IsHermitian.sub
    · change (acomm (T a) (T b))ᴴ = _
      simp [acomm, conjTranspose_mul, (h.1 a).eq, (h.1 b).eq, add_comm]
    · apply isHermitian_one.smul
      change star (delta a b / (N : ℂ)) = _
      simp [star_div₀, delta, apply_ite]
  have ht : X.trace = 0 := by
    simp [X, trace_sub, tr_ac h, trace_smul, trace_one, hn, div_mul_cancel₀]
  obtain ⟨c, hc⟩ := h.2.2.2 X hh ht
  have hc' (k : Fin (N^2-1)) : (c k : ℂ) = d T a b k := by
    have e := congrArg (fun M : Mat N => (M * T k).trace) hc
    simp only [X, sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, h.2.1,
      smul_zero, sub_zero, Matrix.sum_mul, trace_sum, h.2.2.1, smul_eq_mul] at e
    simp [delta, div_eq_mul_inv, mul_ite, ite_mul] at e
    unfold d
    linear_combination -2 * e
  have he : X = ∑ k, d T a b k • T k := by
    simpa only [hc'] using hc
  dsimp [X] at he
  rw [sub_eq_iff_eq_add] at he
  rw [he, add_comm]

lemma contract {T : Fin (N^2-1) → Mat N} (hT : IsGenerators N T)
    (b c g h : Fin (N^2-1)) :
    ∑ a, d T a b c * d T a g h =
      2 * (acomm (T b) (T c) * acomm (T g) (T h)).trace -
        2 / N * delta b c * delta g h := by
  classical
  have e : (acomm (T b) (T c) * acomm (T g) (T h)).trace =
      delta g h / N * delta b c + ∑ a, d T g h a * (acomm (T b) (T c) * T a).trace := by
    rw [expand hT g h]
    simp [mul_add, mul_smul_comm, Matrix.mul_sum, trace_add, trace_sum, tr_ac hT]
  rw [e]
  simp_rw [dcyc (T := T) _ b c, dcyc (T := T) _ g h]
  simp only [d, Finset.mul_sum]
  ring_nf
  congr 1
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  ring

lemma extend {T : Fin (N^2-1) → Mat N} (h : IsGenerators N T)
    {X : Mat N} (hx : X.IsHermitian) (ht : X.trace = 0)
    (f : Mat N → ℂ) (hf : ∀ A B, f (A+B) = f A + f B)
    (hs : ∀ (r : ℂ) A, f (r • A) = r * f A)
    (hz : ∀ a, f (T a) = 0) : f X = 0 := by
  obtain ⟨c, hc⟩ := h.2.2.2 X hx ht
  rw [hc]
  apply Finset.sum_induction _ (fun M => f M = 0)
  · intro A B hA hB
    rw [hf, hA, hB, add_zero]
  · simpa using hs 0 0
  · intro a ha
    rw [hs, hz, mul_zero]

def F (p q r : ℂ) (A B C D : Mat N) : ℂ :=
  (acomm A B * acomm C D).trace -
    p * (A*B).trace * (C*D).trace -
    q * (A*C).trace * (B*D).trace -
    r * (A*D).trace * (B*C).trace

lemma full {T : Fin (N^2-1) → Mat N} (h : IsGenerators N T)
    (p q r : ℂ) (hb : ∀ a b c d, F p q r (T a) (T b) (T c) (T d) = 0)
    (A B C D : Mat N) (ha : A.IsHermitian) (hta : A.trace = 0)
    (hc : B.IsHermitian) (htb : B.trace = 0) (he : C.IsHermitian) (htc : C.trace = 0)
    (hd : D.IsHermitian) (htd : D.trace = 0) : F p q r A B C D = 0 := by
  refine extend h ha hta (fun X => F p q r X B C D) ?_ ?_ (fun a => ?_)
  rotate_left 2
  refine extend h hc htb (fun X => F p q r (T a) X C D) ?_ ?_ (fun b => ?_)
  rotate_left 2
  refine extend h he htc (fun X => F p q r (T a) (T b) X D) ?_ ?_ (fun c => ?_)
  rotate_left 2
  refine extend h hd htd (fun X => F p q r (T a) (T b) (T c) X) ?_ ?_ (fun d => hb a b c d)
  all_goals intros; simp [F, acomm, add_mul, mul_add, trace_add, smul_mul_assoc,
    mul_smul_comm, smul_add, trace_smul]; ring

lemma impossible {T : Fin (N^2-1) → Mat N} (hT : IsGenerators N T) (hn : 3 ≤ N)
    (p q r : ℂ) (hb : ∀ a b c d, F p q r (T a) (T b) (T c) (T d) = 0) : False := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  let k : Fin N := ⟨2, by omega⟩
  have hij : i ≠ j := by intro e; have := congrArg Fin.val e; contradiction
  have hik : i ≠ k := by intro e; have := congrArg Fin.val e; contradiction
  have hjk : j ≠ k := by intro e; have he := congrArg Fin.val e; change (1 : ℕ) = 2 at he; omega
  let X : Mat N := single i i 1 - single j j 1
  let Y : Mat N := single i j 1 + single j i 1
  let Z : Mat N := single i k 1 + single k i 1
  have hx : X.IsHermitian := by simp [X, IsHermitian]
  have hy : Y.IsHermitian := by simp [Y, IsHermitian, add_comm]
  have hz : Z.IsHermitian := by simp [Z, IsHermitian, add_comm]
  have tx : X.trace = 0 := by simp [X]
  have ty : Y.trace = 0 := by simp [Y, hij, Ne.symm hij]
  have tz : Z.trace = 0 := by simp [Z, hik, Ne.symm hik]
  have e₁ := full hT p q r hb X Y X Y hx tx hy ty hx tx hy ty
  have e₂ := full hT p q r hb X Z X Z hx tx hz tz hx tx hz tz
  have xy : acomm X Y = 0 := by
    simp [acomm, X, Y, sub_mul, mul_sub, add_mul, mul_add, hij, Ne.symm hij]
    abel
  have xz : acomm X Z = Z := by
    simp [acomm, X, Z, sub_mul, mul_sub, add_mul, mul_add, hij, Ne.symm hij,
      hik, Ne.symm hik, hjk, Ne.symm hjk]
  simp [F, xy, xz, X, Y, Z, sub_mul, mul_sub, add_mul, mul_add, trace_add, trace_sub,
    hij, Ne.symm hij, hik, Ne.symm hik, hjk, Ne.symm hjk] at e₁ e₂
  norm_num [e₁] at e₂

end OMA.P_mo_308001

open OMA.P_mo_308001

theorem OMA.solution : type_of% @OMA.S_mo_308001.main := by
  intro N T h
  refine ⟨expand h, contract h, ?_⟩
  intro hn he
  obtain ⟨α, β, γ, he⟩ := he
  apply impossible h hn (2*α + 4/N) (2*β) (2*γ)
  intro a b c d
  have e := (contract h a b c d).symm.trans (he a b c d)
  unfold F
  simp only [h.2.2.1]
  ring_nf at e ⊢
  linear_combination e / 2
