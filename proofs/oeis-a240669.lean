/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @mradon1337 (upstream commit 1ee5cc17a6d111cfdac06e8a61e46ac781202b73).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a240669.lean
Changes: added source attribution normalized line endings, and replaced haveI with have for a proposition.
-/

import OMAStatements.S_oeis_a240669

namespace OMA240669
open Finset

def v (p n : ℕ) := n.factorization p
def e (p n : ℕ) := v p n.factorial

lemma v_succ (p n : ℕ) : e p (n+1) = e p n + v p (n+1) := by
  simp [e, v, Nat.factorial_succ, Nat.factorial_ne_zero, add_comm]

lemma v_eq {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ q, q ∣ p ^ (v p b + 1) → (q ∣ a ↔ q ∣ b)) : v p a = v p b := by
  apply le_antisymm
  · by_contra! hh
    have h1 : p ^ (v p b + 1) ∣ a := (hp.pow_dvd_iff_le_factorization ha).2 (by change _ ≤ v p a; omega)
    exact Nat.pow_succ_factorization_not_dvd hb hp ((h _ dvd_rfl).1 h1)
  · have h1 : p ^ (v p b) ∣ b := (hp.pow_dvd_iff_le_factorization hb).2 le_rfl
    exact (hp.pow_dvd_iff_le_factorization ha).1 ((h _ (by simp [pow_succ])).2 h1)

lemma e_forward (p X t : ℕ) (hp : p.Prime)
    (h : ∀ s, 0 < s → s ≤ t → p ^ (v p s + 1) ∣ X) :
    e p (X + t) = e p X + e p t := by
  induction t with
  | zero => simp [e, v]
  | succ t ih =>
    have hv : v p (X+(t+1)) = v p (t+1) := by
      apply v_eq hp (by omega) (by omega)
      intro q hq
      rw [add_comm X]
      exact (Nat.dvd_add_iff_left (hq.trans (h _ (by omega) le_rfl))).symm
    rw [← Nat.add_assoc, v_succ, ih (fun s hs ht => h s hs (by omega)), v_succ,
      Nat.add_assoc X t 1, hv, Nat.add_assoc]

def Q {k : ℕ} (p : Fin k → ℕ) (t : ℕ) : ℕ :=
  ∏ i, ∏ s ∈ range (t+1), p i ^ (v (p i) s + 1)

lemma Q_pos {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (t : ℕ) : 0 < Q p t := by
  unfold Q
  exact prod_pos fun i _ => prod_pos fun s _ => pow_pos (hp i).pos _

lemma Q_dvd {k : ℕ} (p : Fin k → ℕ) (t : ℕ) (i : Fin k) {s : ℕ} (hs : s ≤ t) :
    p i ^ (v (p i) s + 1) ∣ Q p t := by
  unfold Q
  exact (dvd_prod_of_mem (fun u => p i ^ (v (p i) u + 1)) (mem_range.2 (by omega))).trans
    (dvd_prod_of_mem _ (mem_univ i))

lemma e_backward (p Y l : ℕ) (hp : p.Prime) (hl : 0 < l) (hY : l < Y)
    (h : ∀ s, 0 < s → s < l → p ^ (v p s + 1) ∣ Y) :
    e p Y = e p (Y-l) + (e p (l-1) + v p Y) := by
  have hstep (r : ℕ) (hr : r < l) : e p (Y-1) = e p (Y-(r+1)) + e p r := by
    induction r with
    | zero => simp [e, v]
    | succ r ih =>
      have hv : v p (Y-(r+1)) = v p (r+1) := by
        apply v_eq hp (by omega) (by omega)
        intro q hq
        have hy := hq.trans (h (r+1) (by omega) hr)
        constructor
        · intro ha
          have hh := Nat.dvd_sub hy ha
          rwa [show Y - (Y-(r+1)) = r+1 by omega] at hh
        · exact Nat.dvd_sub hy
      rw [ih (by omega), show Y-(r+1) = (Y-(r+1+1))+1 by omega, v_succ, v_succ,
        show Y-(r+1+1)+1 = Y-(r+1) by omega, hv]
      ac_rfl
  have he := hstep (l-1) (by omega)
  rw [show l-1+1 = l by omega] at he
  conv_lhs => rw [show Y = (Y-1)+1 by omega, v_succ, he]
  rw [show Y-1+1 = Y by omega, add_assoc]

lemma v_prod {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (w : Fin k → ℕ) (i : Fin k) :
    v (p i) (∏ j, p j ^ w j) = w i := by
  rw [v, Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
  rw [sum_eq_single i]
  · exact Nat.factorization_pow_self (hp i)
  · intro j hj hij
    rw [(hp j).factorization_pow, Finsupp.single_apply, if_neg (fun h => hij (hi h))]
  · simp

lemma modular {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i).Prime)
    (hi : Function.Injective p) (d m : ℕ) (hd : 0 < d) (hm : 0 < m)
    (a : Fin k → ZMod m) : ∃ n, 0 < n ∧ d ∣ n ∧ ∀ i, (e (p i) n : ZMod m) = a i := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let f : ℕ → (Fin k → ZMod m) := fun n i => (e (p i) n : ZMod m)
  let S : ℕ → Finset (Fin k → ZMod m) := fun l => univ.filter (fun x => ∃ n, 0 < n ∧ l ∣ n ∧ f n = x)
  have memS (l x) : x ∈ S l ↔ ∃ n, 0 < n ∧ l ∣ n ∧ f n = x := by simp [S]
  have hex : ∃ c, ∃ l, 0 < l ∧ d ∣ l ∧ (S l).card = c := ⟨_, d, hd, dvd_rfl, rfl⟩
  obtain ⟨l, hl, hdl, hc⟩ := Nat.find_spec hex
  have stable (L : ℕ) (hL : 0 < L) (h : l ∣ L) : S L = S l := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨n, hn, hLn, rfl⟩ := (memS L x).1 hx
      exact (memS l _).2 ⟨n, hn, h.trans hLn, rfl⟩
    · rw [hc]
      exact Nat.find_min' hex ⟨L, hL, hdl.trans h, rfl⟩
  have hadd (x y) (hx : x ∈ S l) (hy : y ∈ S l) : x+y ∈ S l := by
    obtain ⟨t, ht, hlt, rfl⟩ := (memS l y).1 hy
    let L := l * Q p t
    have hsub : l ∣ L := dvd_mul_right _ _
    have hx' : x ∈ S L := by rw [stable L (Nat.mul_pos hl (Q_pos p hp t)) hsub]; exact hx
    obtain ⟨X, hX, hLX, rfl⟩ := (memS L x).1 hx'
    refine (memS l _).2 ⟨X+t, by omega, Nat.dvd_add (hsub.trans hLX) hlt, ?_⟩
    funext i
    change (e (p i) (X+t) : ZMod m) = (e (p i) X : ZMod m) + (e (p i) t : ZMod m)
    have hQ : Q p t ∣ X := (dvd_mul_left _ _).trans hLX
    rw [e_forward _ _ _ (hp i) (fun s _ hs => (Q_dvd p t i hs).trans hQ), Nat.cast_add]
  let L := l * (2 * Q p l)
  let w : Fin k → ℕ := fun i => (a i - ((e (p i) (l-1) : ZMod m) + (v (p i) L : ZMod m))).val
  let P := ∏ j, p j ^ w j
  let Y := L * P
  have hP : 0 < P := prod_pos fun j _ => pow_pos (hp j).pos _
  have hL : l < L := by
    have hh := Q_pos p hp l
    dsimp [L]
    nlinarith
  have hY : l < Y := hL.trans_le (by dsimp [Y]; exact Nat.le_mul_of_pos_right _ hP)
  have hlY : l ∣ Y := (dvd_mul_right l _).trans (dvd_mul_right L P)
  have hQY : Q p l ∣ Y := ((dvd_mul_left (Q p l) 2).trans (dvd_mul_left _ l)).trans (dvd_mul_right L P)
  have ha : f Y = f (Y-l) + a := by
    funext i
    change (e (p i) Y : ZMod m) = (e (p i) (Y-l) : ZMod m) + a i
    rw [e_backward _ _ _ (hp i) hl hY (fun s _ hs => (Q_dvd p l i hs.le).trans hQY), Nat.cast_add, Nat.cast_add]
    have hv : v (p i) Y = v (p i) L + w i := by
      change (L * P).factorization (p i) = _
      rw [Nat.factorization_mul (by omega : L ≠ 0) hP.ne', Finsupp.add_apply]
      change v (p i) L + v (p i) P = v (p i) L + w i
      rw [show v (p i) P = w i from v_prod p hp hi w i]
    rw [hv, Nat.cast_add]
    dsimp [w]
    rw [ZMod.natCast_zmod_val]
    abel
  let b := f (Y-l)
  have hb : b ∈ S l := (memS l _).2 ⟨Y-l, by omega, Nat.dvd_sub hlY dvd_rfl, rfl⟩
  have hb' : b+a ∈ S l := ha ▸ ((memS l _).2 ⟨Y, by omega, hlY, rfl⟩)
  let T : ↥(S l) → ↥(S l) := fun x => ⟨b+x, hadd b x hb x.prop⟩
  have hT : Function.Injective T := by
    intro x y h
    apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val h)
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hT ⟨b+a, hb'⟩
  have hxa : (x : Fin k → ZMod m) = a := add_left_cancel (congrArg Subtype.val hx)
  obtain ⟨n, hn, hln, hfn⟩ := (memS l _).1 x.prop
  exact ⟨n, hn, hdl.trans hln, fun i => congrFun (hfn.trans hxa) i⟩

def ds (n : ℕ) := (Nat.digits 2 n).sum

lemma ds_rec (n : ℕ) : ds n = n % 2 + ds (n/2) := by
  by_cases h : n = 0
  · simp [h, ds]
  · unfold ds
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) h, List.sum_cons]

lemma ds_split (B x y : ℕ) (hx : x < 2^B) : ds (x+2^B*y) = ds x + ds y := by
  induction B generalizing x with
  | zero =>
    have h : x = 0 := by simpa using hx
    simp [h, ds]
  | succ B ih =>
    have hx' : x / 2 < 2^B := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hx)
    have he : x+2^(B+1)*y = x+(2^B*y)*2 := by rw [pow_succ]; ring
    rw [he, ds_rec (x+(2^B*y)*2), Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by decide), ih _ hx', ← add_assoc, ← ds_rec]

lemma ds_program (y b : ℕ) (hy : 0 < y) :
    ∃ x, Nat.ModEq 2 (ds (x+y)) (ds x+b) := by
  let L := Nat.log 2 y
  have hlo : 2^L ≤ y := Nat.pow_log_le_self 2 hy.ne'
  have hhi : y < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  let r := y-2^L
  have he : y = r+2^L*1 := by dsimp [r]; omega
  have hlt : r < 2^L := by rw [pow_succ] at hhi; dsimp [r]; omega
  by_cases h : Nat.ModEq 2 (ds y) b
  · exact ⟨0, by simpa [ds] using h⟩
  · refine ⟨2^L, ?_⟩
    have he' : 2^L+y = r+2^(L+1)*1 := by rw [pow_succ]; omega
    have h1 : ds 1 = 1 := by decide
    have hlt' : r < 2^(L+1) := by rw [pow_succ]; omega
    have hh : ds (2^L+y) = ds y := by
      rw [he', ds_split _ _ _ hlt', he, ds_split _ _ _ hlt]
    have h2 : ds (2^L) = 1 := by
      simpa [ds, h1] using ds_split L 0 1 (by positivity)
    rw [hh, h2]
    unfold Nat.ModEq at *
    omega

variable {k : ℕ} (p : Fin k → ℕ)

lemma shift (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (B : ℕ) :
    ∃ t, 0 < t ∧ 2 ∣ t ∧ ∀ i, 0 < e (p i) t ∧ 2^B ∣ e (p i) t := by
  let P := ∏ i, p i
  have hP : 0 < P := prod_pos fun i _ => (hp i).pos
  obtain ⟨t, ht, hd, hm⟩ := modular p hp hi (2*P) (2^B) (by positivity) (by positivity) 0
  refine ⟨t, ht, (dvd_mul_right 2 P).trans hd, fun i => ⟨?_, ?_⟩⟩
  · have hpt : p i ∣ t := (dvd_prod_of_mem p (mem_univ i)).trans ((dvd_mul_left P 2).trans hd)
    have hf := Nat.dvd_factorial (hp i).pos (Nat.le_of_dvd ht hpt)
    exact (hp i).pow_dvd_iff_le_factorization (Nat.factorial_ne_zero t) |>.1 (by simpa using hf)
  · exact (ZMod.natCast_eq_zero_iff _ _).1 (hm i)

lemma table (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (A : List (Fin k → Fin 2)) :
    ∃ (B T : ℕ) (c : Fin k → ℕ), (∀ i, c i < 2^B) ∧ ∀ a ∈ A,
      ∃ t, 0 < t ∧ t ≤ T ∧ 2 ∣ t ∧ ∀ i, c i + e (p i) t < 2^B ∧
        Nat.ModEq 2 (ds (c i + e (p i) t)) (ds (c i) + (a i).val) := by
  classical
  induction A with
  | nil => exact ⟨0, 0, fun _ => 0, fun _ => by simp, by simp⟩
  | cons a A ih =>
    obtain ⟨B,T,c,hc,hA⟩ := ih
    obtain ⟨t, ht, ht2, ht'⟩ := shift p hp hi B
    let y : Fin k → ℕ := fun i => e (p i) t / 2^B
    have hy (i) : 2^B * y i = e (p i) t := Nat.mul_div_cancel' (ht' i).2
    have hpos (i) : 0 < y i := by
      by_contra! h
      have hz : y i = 0 := by omega
      have hh := (ht' i).1
      rw [← hy i, hz, mul_zero] at hh
      exact (Nat.lt_irrefl 0) hh
    choose x hx using fun i => ds_program (y i) (a i).val (hpos i)
    let W := ∑ i, (x i + y i)
    have hW (i) : x i + y i < 2^W :=
      (single_le_sum (f := fun j => x j + y j) (fun j _ => Nat.zero_le _) (mem_univ i)).trans_lt (Nat.lt_two_pow_self)
    have bound (u z : ℕ) (hu : u < 2^B) (hz : z < 2^W) : u+2^B*z < 2^(B+W) := by
      rw [pow_add]
      have hh := Nat.mul_le_mul_left (2^B) (Nat.succ_le_of_lt hz)
      rw [Nat.succ_eq_add_one, mul_add, mul_one] at hh
      omega
    let C : Fin k → ℕ := fun i => c i + 2^B*x i
    refine ⟨B+W, max t T, C, fun i => bound (c i) (x i) (hc i) (by have := hW i; omega), ?_⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · refine ⟨t, ht, le_max_left _ _, ht2, fun i => ?_⟩
      have he : C i + e (p i) t = c i + 2^B*(x i + y i) := by dsimp [C]; rw [← hy i]; ring
      constructor
      · rw [he]; exact bound (c i) (x i + y i) (hc i) (hW i)
      · rw [he, ds_split B _ _ (hc i), show ds (C i) = ds (c i) + ds (x i) from ds_split B _ _ (hc i), add_assoc]
        exact (Nat.ModEq.refl _).add (hx i)
    · obtain ⟨s, hs, hsT, hs2, hs'⟩ := hA b hb
      refine ⟨s, hs, hsT.trans (le_max_right _ _), hs2, fun i => ?_⟩
      have he : C i + e (p i) s = (c i + e (p i) s) + 2^B*x i := by dsimp [C]; ac_rfl
      constructor
      · rw [he]; exact bound _ _ (hs' i).1 (by have := hW i; omega)
      · rw [he, ds_split B _ _ (hs' i).1, show ds (C i) = ds (c i) + ds (x i) from ds_split B _ _ (hc i), add_right_comm (ds (c i))]
        exact (hs' i).2.add (Nat.ModEq.refl _)

lemma patterns (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) : ∃ n, 0 < n ∧ ∀ i, Odd (ds (e (p i) (2*n))) := by
  classical
  obtain ⟨B,T,c,hc,ht⟩ := table p hp hi (univ : Finset (Fin k → Fin 2)).toList
  obtain ⟨X,hX,hXd,hXm⟩ := modular p hp hi (2*Q p T) (2^B) (Nat.mul_pos (by decide) (Q_pos p hp T)) (by positivity) (fun i => (c i : ZMod _))
  let U : Fin k → ℕ := fun i => e (p i) X / 2^B
  have hXeq (i) : e (p i) X = c i + 2^B * U i := by
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).1 (hXm i)
    change e (p i) X % 2^B = c i % 2^B at hm
    rw [Nat.mod_eq_of_lt (hc i)] at hm
    have h := Nat.mod_add_div (e (p i) X) (2^B)
    rw [hm] at h
    exact h.symm
  let a : Fin k → Fin 2 := fun i => ⟨(1 + ds (U i) + ds (c i)) % 2, Nat.mod_lt _ (by decide)⟩
  obtain ⟨t, htpos, htT, ht2, hs⟩ := ht a (by simp)
  have h2 : 2 ∣ X+t := Nat.dvd_add ((dvd_mul_right 2 _).trans hXd) ht2
  obtain ⟨n, hn⟩ := h2
  refine ⟨n, by omega, fun i => ?_⟩
  have hQ : Q p T ∣ X := (dvd_mul_left _ 2).trans hXd
  rw [← hn, e_forward _ _ _ (hp i) (fun s _ hst => (Q_dvd p T i (hst.trans htT)).trans hQ), hXeq i,
    add_right_comm (c i), ds_split _ _ _ (hs i).1, Nat.odd_iff]
  have hh := (hs i).2
  change ds (c i + e (p i) t) % 2 = (ds (c i) + (1 + ds (U i) + ds (c i)) % 2) % 2 at hh
  omega

end OMA240669

theorem OMA.solution : type_of% @OMA.S_oeis_a240669.main := by
  intro k
  let p : Fin k → ℕ := fun i => Nat.nth Nat.Prime i.val
  have hp : ∀ i, (p i).Prime := fun i => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val
  have hi : Function.Injective p := fun i j h => Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  obtain ⟨n, hn, h⟩ := OMA240669.patterns p hp hi
  refine ⟨n, hn, fun i hik => ?_⟩
  exact h ⟨i, hik⟩
