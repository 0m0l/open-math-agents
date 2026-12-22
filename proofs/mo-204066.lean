import OMAStatements.S_mo_204066
import Mathlib

/-!
# Proof for mo-204066: Margulis' Cayley graphs of `SL(2, 𝔽_p)` have logarithmic girth

Source: https://mathoverflow.net/questions/204066
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Credit: the argument is the one cited in A. Valette's answer on the question (Margulis,
Combinatorica 2 (1982); Davidoff-Sarnak-Valette, appendix). We take `c = 1 / (8 log 3)`.

1. Ping-pong in `ℤ²`: `A = [[1,2],[0,1]]`, `B = [[1,0],[2,1]]` and their inverses map explicit
   cones into each other, so every nonempty reduced word in them is a nontrivial integer matrix.
2. A word of length `k` has entries of absolute value at most `3^k`.
3. A cycle in the Cayley graph gives a nonempty reduced word (a trail never backtracks) whose
   image mod `p` is the identity. Some entry of `W - 1` is a nonzero multiple of `p`, so
   `p ≤ 3^k + 1 ≤ 3^(k+1)`, and `log |SL(2, 𝔽_p)| ≤ 4 log p ≤ 8 k log 3`.
-/

open OMA.S_mo_204066 SimpleGraph

namespace OMA.P_mo_204066

/-- The four letters `A, A⁻¹, B, B⁻¹`. -/
inductive Letter
  | a | a' | b | b'
  deriving DecidableEq

/-- Formal inverse of a letter. -/
def Letter.inv : Letter → Letter
  | .a => .a'
  | .a' => .a
  | .b => .b'
  | .b' => .b

/-- The integer matrix of a letter. -/
def mat : Letter → Matrix (Fin 2) (Fin 2) ℤ
  | .a => !![1, 2; 0, 1]
  | .a' => !![1, -2; 0, 1]
  | .b => !![1, 0; 2, 1]
  | .b' => !![1, 0; -2, 1]

/-- The ping-pong cones in `ℤ²`. -/
def T : Letter → (Fin 2 → ℤ) → Prop
  | .a, v => (0 ≤ v 1 ∧ v 1 < v 0) ∨ (v 0 < v 1 ∧ v 1 ≤ 0)
  | .a', v => (0 ≤ -v 1 ∧ -v 1 < v 0) ∨ (v 0 < -v 1 ∧ -v 1 ≤ 0)
  | .b, v => (0 ≤ v 0 ∧ v 0 < v 1) ∨ (v 1 < v 0 ∧ v 0 ≤ 0)
  | .b', v => (0 ≤ -v 0 ∧ -v 0 < v 1) ∨ (v 1 < -v 0 ∧ -v 0 ≤ 0)

/-- A point of each cone lying in no other cone. -/
def pt : Letter → Fin 2 → ℤ
  | .a => ![2, 1]
  | .a' => ![2, -1]
  | .b => ![1, 2]
  | .b' => ![-1, 2]

/-- Reduced words: no letter is followed by its inverse. -/
def Reduced : List Letter → Prop
  | [] => True
  | [_] => True
  | x :: y :: r => y ≠ x.inv ∧ Reduced (y :: r)

theorem reduced_cons_cons (x y : Letter) (r : List Letter) :
    Reduced (x :: y :: r) ↔ y ≠ x.inv ∧ Reduced (y :: r) := Iff.rfl

/-- The last letter of `l :: ws`. -/
def lastL : Letter → List Letter → Letter
  | l, [] => l
  | _, x :: r => lastL x r

theorem mulVec_zero' (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    (M.mulVec v) 0 = M 0 0 * v 0 + M 0 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mulVec_one' (M : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    (M.mulVec v) 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The ping-pong step. -/
theorem ping (l l' : Letter) (h : l' ≠ l.inv) (v : Fin 2 → ℤ) (hv : T l' v) :
    T l ((mat l).mulVec v) := by
  cases l <;> cases l' <;>
    simp [T, Letter.inv, mat, mulVec_zero', mulVec_one'] at h hv ⊢ <;> omega

theorem pong (v : Fin 2 → ℤ) (l' : Letter) : ∀ (ws : List Letter) (l : Letter),
    Reduced (l :: ws) → l' ≠ (lastL l ws).inv → T l' v →
      T l ((((l :: ws).map mat).prod).mulVec v)
  | [], l, _, h, hv => by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact ping l l' h v hv
  | x :: r, l, hr, h, hv => by
      have hr' := (reduced_cons_cons l x r).mp hr
      have ih := pong v l' r x hr'.2 h hv
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      exact ping l x hr'.1 _ ih

theorem pt_T (l : Letter) : T l (pt l) := by
  cases l <;> simp [T, pt]

theorem pt_only (l m : Letter) : T l (pt m) → l = m := by
  cases l <;> cases m <;> simp [T, pt]

/-- Every nonempty reduced word is a nontrivial matrix (freeness, by ping-pong). -/
theorem ne_one (l : Letter) (ws : List Letter) (hr : Reduced (l :: ws)) :
    ((l :: ws).map mat).prod ≠ 1 := by
  obtain ⟨m, hm1, hm2⟩ : ∃ m : Letter, m ≠ l ∧ m ≠ (lastL l ws).inv := by
    generalize lastL l ws = z
    cases l <;> cases z <;>
      first
        | exact ⟨.a, by decide, by decide⟩
        | exact ⟨.a', by decide, by decide⟩
        | exact ⟨.b, by decide, by decide⟩
  intro h
  have key := pong (pt m) m ws l hr hm2 (pt_T m)
  rw [h, Matrix.one_mulVec] at key
  exact hm1 (pt_only l m key).symm

/-- Entries of a word of length `k` are at most `3^k` in absolute value. -/
theorem entry_bound : ∀ (ws : List Letter) (i j : Fin 2),
    |((ws.map mat).prod) i j| ≤ 3 ^ ws.length
  | [], i, j => by
      simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
      rw [Matrix.one_apply]
      split_ifs <;> simp
  | l :: r, i, j => by
      obtain ⟨h0a, h0b⟩ := abs_le.mp (entry_bound r 0 j)
      obtain ⟨h1a, h1b⟩ := abs_le.mp (entry_bound r 1 j)
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ, Matrix.mul_apply,
        Fin.sum_univ_two, abs_le]
      generalize (List.map mat r).prod 0 j = x at h0a h0b ⊢
      generalize (List.map mat r).prod 1 j = y at h1a h1b ⊢
      generalize (3 : ℤ) ^ r.length = t at h0a h0b h1a h1b ⊢
      cases l <;> fin_cases i <;> refine ⟨?_, ?_⟩ <;> (try simp [mat]) <;> linarith

variable (p : ℕ)

/-- The letters as elements of `SL(2, ZMod p)`. -/
def liftL : Letter → Matrix.SpecialLinearGroup (Fin 2) (ZMod p)
  | .a => genA p
  | .a' => (genA p)⁻¹
  | .b => genB p
  | .b' => (genB p)⁻¹

theorem coe_genA : ((genA p : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, 2; 0, 1] := rfl

theorem coe_genB : ((genB p : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
    Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, 0; 2, 1] := rfl

theorem coe_liftL (l : Letter) :
    ((liftL p l : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      (Int.castRingHom (ZMod p)).mapMatrix (mat l) := by
  cases l <;>
    simp only [liftL, mat, Matrix.SpecialLinearGroup.coe_inv, coe_genA, coe_genB,
      Matrix.adjugate_fin_two_of] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp

theorem liftL_inv (l : Letter) : liftL p l.inv = (liftL p l)⁻¹ := by
  cases l <;> simp [liftL, Letter.inv]

theorem mem_gens {g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)} (hg : g ∈ gens p) :
    ∃ l, liftL p l = g := by
  simp only [gens, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  exacts [⟨.a, rfl⟩, ⟨.a', rfl⟩, ⟨.b, rfl⟩, ⟨.b', rfl⟩]

theorem exists_letter {u x : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)}
    (h : (mulCayley (gens p)).Adj u x) : ∃ l, liftL p l = u⁻¹ * x := by
  rw [mulCayley_adj] at h
  rcases h.2 with h | h
  · exact mem_gens p h
  · obtain ⟨l, hl⟩ := mem_gens p h
    exact ⟨l.inv, by rw [liftL_inv, hl]; group⟩

/-- The word read along a walk. -/
noncomputable def letters : ∀ {u v : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)},
    (mulCayley (gens p)).Walk u v → List Letter
  | _, _, Walk.nil => []
  | _, _, Walk.cons h w => Classical.choose (exists_letter p h) :: letters w

theorem letters_cons {u x v : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)}
    (h : (mulCayley (gens p)).Adj u x) (w : (mulCayley (gens p)).Walk x v) :
    letters p (Walk.cons h w) = Classical.choose (exists_letter p h) :: letters p w := rfl

theorem letters_length {u v : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)}
    (w : (mulCayley (gens p)).Walk u v) : (letters p w).length = w.length := by
  induction w with
  | nil => rfl
  | cons h w ih => rw [letters_cons, List.length_cons, ih, Walk.length_cons]

theorem letters_prod {u v : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)}
    (w : (mulCayley (gens p)).Walk u v) : ((letters p w).map (liftL p)).prod = u⁻¹ * v := by
  induction w with
  | nil => simp [letters]
  | cons h w ih =>
      rw [letters_cons, List.map_cons, List.prod_cons, ih,
        Classical.choose_spec (exists_letter p h)]
      group

theorem cast_word (ws : List Letter) :
    (Int.castRingHom (ZMod p)).mapMatrix ((ws.map mat).prod) =
      (((ws.map (liftL p)).prod : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  induction ws with
  | nil => simp
  | cons l r ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih,
        Matrix.SpecialLinearGroup.coe_mul, coe_liftL]

theorem reduced_letters {u v : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)}
    (w : (mulCayley (gens p)).Walk u v) (ht : w.IsTrail) : Reduced (letters p w) := by
  induction w with
  | nil => trivial
  | @cons u x v h w ih =>
      have ht' := (Walk.isTrail_cons h w).mp ht
      cases w with
      | nil =>
          rw [letters_cons]
          show Reduced [_]
          trivial
      | @cons _ y _ h' w' =>
          rw [letters_cons, letters_cons, reduced_cons_cons]
          refine ⟨?_, ?_⟩
          · intro hll
            apply ht'.2
            have e1 := Classical.choose_spec (exists_letter p h)
            have e2 := Classical.choose_spec (exists_letter p h')
            rw [hll, liftL_inv, e1] at e2
            have e3 : x⁻¹ * y = x⁻¹ * u := by rw [← e2]; group
            have e4 : y = u := mul_left_cancel e3
            rw [Walk.edges_cons]
            exact List.mem_cons.mpr (Or.inl (by rw [e4]; exact Sym2.eq_swap))
          · have := ih ht'.1
            rwa [letters_cons] at this

theorem card_le (hp : p.Prime) :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ≤ p ^ 4 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have h1 : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ≤
      Nat.card (Fin 2 → Fin 2 → ZMod p) :=
    Nat.card_le_card_of_injective
      (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
        ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) : Fin 2 → Fin 2 → ZMod p))
      (fun a b hab => Subtype.ext hab)
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h1
  calc _ ≤ (p ^ 2) ^ 2 := h1
    _ = p ^ 4 := by ring

theorem card_pos' (hp : p.Prime) : 0 < Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Finite (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :=
    Finite.of_injective
      (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) =>
        ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) : Fin 2 → Fin 2 → ZMod p))
      (fun a b hab => Subtype.ext hab)
  exact Nat.card_pos

/-- A cycle of length `k` forces `p ≤ 3^k + 1`. -/
theorem prime_le (hp : p.Prime) (v : Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
    (w : (mulCayley (gens p)).Walk v v) (hc : w.IsCycle) :
    (p : ℤ) ≤ 3 ^ w.length + 1 := by
  have h3 := hc.isCircuit.three_le_length
  have hlen := letters_length p w
  have hred := reduced_letters p w hc.isCircuit.isTrail
  have hprod := cast_word p (letters p w)
  rw [letters_prod, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one] at hprod
  cases hlw : letters p w with
  | nil =>
      rw [hlw, List.length_nil] at hlen
      omega
  | cons l ws =>
      rw [hlw] at hlen hred hprod
      have hne := ne_one l ws hred
      obtain ⟨i, j, hij⟩ : ∃ i j, ((l :: ws).map mat).prod i j ≠
          (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
        by_contra hcon
        push_neg at hcon
        exact hne (Matrix.ext hcon)
      have hprod' : (Int.castRingHom (ZMod p)).mapMatrix ((l :: ws).map mat).prod =
          (Int.castRingHom (ZMod p)).mapMatrix 1 := by rw [hprod, map_one]
      have hc' := congrFun (congrFun hprod' i) j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at hc'
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hc'
      have hd : (1 : Matrix (Fin 2) (Fin 2) ℤ) i j - ((l :: ws).map mat).prod i j ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm hij)
      have hle := Int.le_of_dvd (abs_pos.mpr hd) ((dvd_abs _ _).mpr hc')
      obtain ⟨hb1, hb2⟩ := abs_le.mp (entry_bound (l :: ws) i j)
      have h1 : |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 1 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      obtain ⟨h1a, h1b⟩ := abs_le.mp h1
      have hb : |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j - ((l :: ws).map mat).prod i j| ≤
          3 ^ (l :: ws).length + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hlen] at hb
      linarith

end OMA.P_mo_204066

open OMA.P_mo_204066 in
theorem OMA.solution : type_of% @OMA.S_mo_204066.main := by
  have hL : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨1 / (8 * Real.log 3), div_pos one_pos (by linarith), ?_⟩
  intro p hp v w hc
  have h3 := hc.isCircuit.three_le_length
  have hk := prime_le p hp v w hc
  set k := w.length with hkdef
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpow : (p : ℝ) ≤ 3 ^ (k + 1) := by
    have h1 : (1 : ℤ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    have h2 : (p : ℤ) ≤ 3 ^ (k + 1) := by rw [pow_succ]; linarith
    exact_mod_cast h2
  have hlogp : Real.log p ≤ ((k + 1 : ℕ) : ℝ) * Real.log 3 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hpow)
  have hcard : (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) : ℝ) ≤ (p : ℝ) ^ 4 := by
    exact_mod_cast card_le p hp
  have hcpos : (0 : ℝ) < Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) := by
    exact_mod_cast card_pos' p hp
  have hlogc : Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))) ≤
      ((4 : ℕ) : ℝ) * Real.log p := by
    rw [← Real.log_pow]
    exact Real.log_le_log hcpos hcard
  push_cast at hlogp hlogc
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast h3
  have hkL : 0 ≤ ((k : ℝ) - 1) * Real.log 3 := mul_nonneg (by linarith) hL.le
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
  nlinarith
