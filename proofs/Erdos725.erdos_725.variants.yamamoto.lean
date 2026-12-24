import FormalConjectures.ErdosProblems.«725»
import Mathlib

open Finset Erdos725 Filter Asymptotics
open scoped Classical Topology

private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
private abbrev Board (n : ℕ) := Finset (Fin n × Fin n)
private noncomputable def row {n} (F : Board n) (i : Fin n) := univ.filter fun j => (i, j) ∈ F
private noncomputable def col {n} (F : Board n) (j : Fin n) := univ.filter fun i => (i, j) ∈ F
private def Sparse {n} (F : Board n) (r : ℕ) := (∀ i, (row F i).card ≤ r) ∧ ∀ j, (col F j).card ≤ r
private noncomputable def avoids {n} (F : Board n) := (univ : Finset (Perm n)).filter fun p => ∀ i, (i, p i) ∉ F
private noncomputable def safe {n} (F : Board n) (p : Perm n) (i j : Fin n) :=
  univ \ ((univ.filter fun z => (i, p z) ∈ F) ∪ col F j)
private noncomputable def lo (n r : ℕ) : ℝ := 1 - 1 / (n - 2 * (r : ℝ))
private noncomputable def hi (n r : ℕ) : ℝ := 1 - (n - 2 * (r : ℝ) - 2) / ((n : ℝ) ^ 2 + n)

private lemma cnt_ch {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (t : α → Finset β) (u : Finset γ) (k : ℕ) (ht : ∀ a ∈ s, k ≤ (t a).card)
    (f : (Σ _ : α, β) → γ) (hf : ∀ a ∈ s, ∀ b ∈ t a, f ⟨a, b⟩ ∈ u)
    (hinj : ∀ a ∈ s, ∀ b ∈ t a, ∀ a' ∈ s, ∀ b' ∈ t a', f ⟨a, b⟩ = f ⟨a', b'⟩ → a = a' ∧ b = b') : s.card * k ≤ u.card :=
  calc _ = ∑ _ ∈ s, k := by simp
    _ ≤ (s.sigma t).card := by rw [card_sigma]; exact sum_le_sum ht
    _ ≤ _ := card_le_card_of_injOn f (fun ⟨a, b⟩ h => hf a (mem_sigma.mp h).1 b (mem_sigma.mp h).2)
        fun ⟨a, b⟩ h ⟨a', b'⟩ h' e => by
          obtain ⟨rfl, rfl⟩ := hinj a (mem_sigma.mp h).1 b (mem_sigma.mp h).2 a' (mem_sigma.mp h').1 b' (mem_sigma.mp h').2 e; rfl

private lemma switches {n r : ℕ} (F : Board n) (hF : Sparse F r) (i j : Fin n) (hij : (i, j) ∉ F) :
    let U := (avoids F).filter fun p => p i = j
    let B := (avoids F).filter fun p => p i ≠ j
    U.card * (n - 2 * r) ≤ (avoids F).card ∧ B.card * (n - 2 * r - 2) ≤ U.card * n ^ 2 := by
  dsimp only
  let U := (avoids F).filter fun p => p i = j
  let B := (avoids F).filter fun p => p i ≠ j
  have sCard (p : Perm n) (a b : Fin n) : n - 2 * r ≤ (safe F p a b).card := by
    let Q := univ.filter fun z => (a, p z) ∈ F
    have hb : Q.card ≤ (row F a).card := card_le_card_of_injOn p (fun _ hx => by simpa [Q, row] using hx) p.injective.injOn
    have hc := card_union_le Q (col F b)
    have hu : (safe F p a b).card = n - (Q ∪ col F b).card := by unfold safe; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := hF.1 a; have := hF.2 b; omega
  refine ⟨cnt_ch U (fun p => safe F p i j) (avoids F) _ (fun p _ => sCard p i j) (fun v => v.1 * Equiv.swap i v.2) (fun p hp z hz => ?_) (fun p hp z _ q hq w _ e => ?_), ?_⟩
  · obtain ⟨hal, he⟩ := mem_filter.mp hp; obtain ⟨hs, ht⟩ := by simpa [safe, col] using hz
    refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
    change (a, p (Equiv.swap i z a)) ∉ F
    by_cases h : a = i
    · simpa [h] using hs
    by_cases h' : a = z
    · simpa [h', he] using ht
    simpa [Equiv.swap_apply_of_ne_of_ne h h'] using (mem_filter.mp hal).2 a
  · have hpj := (mem_filter.mp hp).2; have hqj := (mem_filter.mp hq).2
    change p * Equiv.swap i z = q * Equiv.swap i w at e
    have hz : (p * Equiv.swap i z) z = j := by simp [Equiv.Perm.mul_apply, hpj]
    have hw : (q * Equiv.swap i w) w = j := by simp [Equiv.Perm.mul_apply, hqj]
    rw [e] at hz; have eq := (q * Equiv.swap i w).injective (hz.trans hw.symm); subst w
    exact ⟨mul_right_cancel e, rfl⟩
  · let good (p : Perm n) := ((safe F p (p.symm j) (p i)).erase i).erase (p.symm j)
    let cyc (y z : Fin n) : Perm n := Equiv.swap i y * Equiv.swap y z
    let tgt := (U ×ˢ (univ : Finset (Fin n))) ×ˢ (univ : Finset (Fin n))
    rw [← show tgt.card = U.card * n ^ 2 by simp [tgt, pow_two, Nat.mul_assoc]]
    refine cnt_ch B good tgt (n - 2 * r - 2) (fun p _ => by
      have := sCard p (p.symm j) (p i); have := pred_card_le_card_erase (s := safe F p (p.symm j) (p i)) (a := i)
      have := pred_card_le_card_erase (s := (safe F p (p.symm j) (p i)).erase i) (a := p.symm j); dsimp [good]; omega)
      (fun v => ((v.1 * cyc (v.1.symm j) v.2, v.1.symm j), v.2)) (fun p hp z hz => ?_)
      (fun p _ z _ q _ w _ e => by
        have hz : z = w := congrArg Prod.snd e; have hy : p.symm j = q.symm j := congrArg (fun v => v.1.2) e
        have hm : p * cyc (p.symm j) z = q * cyc (q.symm j) w := congrArg (fun v => v.1.1) e
        rw [hz, hy] at hm; exact ⟨mul_right_cancel hm, hz⟩)
    set y := p.symm j; have py : p y = j := p.apply_symm_apply _
    have yi : y ≠ i := fun e => (mem_filter.mp hp).2 (e ▸ py)
    obtain ⟨zy, hz⟩ := mem_erase.mp hz; obtain ⟨zi, hz⟩ := mem_erase.mp hz
    obtain ⟨hy, hz'⟩ := by simpa [safe, col] using hz
    change z ≠ y at zy; change (y, p z) ∉ F at hy
    have cns : (p * cyc y z) i = j := by simp [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne yi.symm zi.symm, py]
    refine mem_product.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩, cns⟩, mem_univ _⟩, mem_univ _⟩
    by_cases ai : a = i
    · simpa only [ai, cns] using hij
    by_cases ay : a = y
    · subst a; simpa [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne zi zy] using hy
    by_cases az : a = z
    · subst a; simpa [cyc, Equiv.Perm.mul_apply] using hz'
    simpa [cyc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ay az, Equiv.swap_apply_of_ne_of_ne ai ay] using (mem_filter.mp (mem_filter.mp hp).1).2 a

private lemma bd_bds {n r : ℕ} (hn : 10 * (r + 1) ≤ n) (F : Board n) (h : Sparse F r) :
    (n.factorial : ℝ) * lo n r ^ F.card ≤ (avoids F).card ∧ ((avoids F).card : ℝ) ≤ n.factorial * hi n r ^ F.card := by
  have hnr : 10 * ((r : ℝ) + 1) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlnn : 0 ≤ lo n r := sub_nonneg.mpr ((div_le_one (by linarith : 0 < (n : ℝ) - 2 * r)).2 (by linarith))
  have hhnn : 0 ≤ hi n r := sub_nonneg.mpr ((div_le_one (by positivity : 0 < (n : ℝ) ^ 2 + n)).2 (by nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) r]))
  induction F using Finset.induction_on with
  | empty => simp [avoids, Fintype.card_perm]
  | @insert a F ha ih =>
    obtain ⟨i, j⟩ := a
    have hf : Sparse F r := ⟨fun x => (card_le_card fun _ hx => mem_filter.mpr ⟨mem_univ _, subset_insert (i, j) F (mem_filter.mp hx).2⟩).trans (h.1 x),
      fun y => (card_le_card fun _ hx => mem_filter.mpr ⟨mem_univ _, subset_insert (i, j) F (mem_filter.mp hx).2⟩).trans (h.2 y)⟩
    obtain ⟨h1, h2⟩ := ih hf
    let U := (avoids F).filter fun p => p i = j; let B := (avoids F).filter fun p => p i ≠ j
    have he : avoids (insert (i, j) F) = B := by
      ext p; simp only [avoids, B, mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq, not_or]
      exact ⟨fun h => ⟨fun x => (h x).2, fun e => (h i).1 ⟨rfl, e⟩⟩, fun ⟨h, h'⟩ x => ⟨fun ⟨e, e'⟩ => h' (e ▸ e'), h x⟩⟩
    have hadd : (U.card : ℝ) + B.card = (avoids F).card := by exact_mod_cast card_filter_add_card_filter_not (s := avoids F) fun p => p i = j
    obtain ⟨sa, sb⟩ := switches F hf i j ha
    have ha' : (U.card : ℝ) * (n - 2 * (r : ℝ)) ≤ (avoids F).card := by simpa [Nat.cast_sub (by omega : 2 * r ≤ n)] using (by exact_mod_cast sa : ((U.card * (n - 2 * r) : ℕ) : ℝ) ≤ (avoids F).card)
    have hb' : (B.card : ℝ) * (n - 2 * (r : ℝ) - 2) ≤ U.card * (n : ℝ) ^ 2 := by simpa [Nat.cast_sub (by omega : 2 * r ≤ n), Nat.cast_sub (by omega : 2 ≤ n - 2 * r)] using (by exact_mod_cast sb : ((B.card * (n - 2 * r - 2) : ℕ) : ℝ) ≤ ((U.card * n ^ 2 : ℕ) : ℝ))
    have s1 : lo n r * (avoids F).card ≤ (B.card : ℝ) := by
      rw [lo, sub_mul, one_mul, one_div, inv_mul_eq_div]; linarith [(le_div_iff₀ (by linarith : 0 < (n : ℝ) - 2 * r)).2 ha']
    have s2 : (B.card : ℝ) ≤ hi n r * (avoids F).card := by
      rw [hi, sub_mul, one_mul, div_mul_eq_mul_div]
      refine le_sub_comm.mp ((div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2 + n)).2 ?_)
      rw [← hadd]; nlinarith [show 0 ≤ (U.card : ℝ) * (2 * r + 2) by positivity]
    rw [he, card_insert_of_notMem ha, pow_succ, pow_succ]
    exact ⟨calc _ = lo n r * ((n.factorial : ℝ) * lo n r ^ F.card) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left h1 hlnn).trans s1,
      calc _ ≤ hi n r * ((n.factorial : ℝ) * hi n r ^ F.card) := s2.trans (mul_le_mul_of_nonneg_left h2 hhnn)
        _ = _ := by ring⟩

private abbrev Rect (r n : ℕ) := {M : Fin r → Fin n → Fin n // IsLatinRectangle M}
private noncomputable def used {r n} (M : Rect r n) : Board n := univ.image fun x : Fin r × Fin n => (x.2, M.val x.1 x.2)

private lemma rect_bds {n k : ℕ} (hn : 10 * (k + 1) ≤ n) (r : ℕ) (hr : r ≤ k) :
    (n.factorial : ℝ) ^ r * lo n k ^ (n * r.choose 2) ≤ L r n ∧ (L r n : ℝ) ≤ (n.factorial : ℝ) ^ r * hi n k ^ (n * r.choose 2) := by
  have hnr : 10 * ((k : ℝ) + 1) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlnn : 0 ≤ lo n k := sub_nonneg.mpr ((div_le_one (by linarith : 0 < (n : ℝ) - 2 * k)).2 (by linarith))
  have hhnn : 0 ≤ hi n k := sub_nonneg.mpr ((div_le_one (by positivity : 0 < (n : ℝ) ^ 2 + n)).2 (by nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) k]))
  induction r with
  | zero =>
    have z0 : L 0 n = 1 := (Nat.card_congr ⟨fun _ => (), fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ a => Fin.elim0 a⟩,
      fun _ => Subtype.ext (funext fun i => Fin.elim0 i), fun _ => rfl⟩ : Nat.card (Rect 0 n) = Nat.card Unit).trans (by simp)
    simp [z0]
  | succ r ih =>
    obtain ⟨lh, uh⟩ := ih (by omega)
    have mu {M : Rect r n} {i j : Fin n} : (i, j) ∈ used M ↔ ∃ a, M.val a i = j := by
      simp only [used, mem_image, mem_univ, true_and, Prod.exists, Prod.mk.injEq]; aesop
    have uc (M : Rect r n) : (used M).card = n * r := by
      rw [used, card_image_of_injective _ fun x y h => by
        rcases x with ⟨a, i⟩; rcases y with ⟨b, j⟩; obtain ⟨rfl, he⟩ := Prod.mk.inj h; exact Prod.ext (M.property.2 i he) rfl]
      simp [Nat.mul_comm]
    have us (M : Rect r n) : Sparse (used M) k := by
      let pR (a : Fin r) : Perm n := Equiv.ofBijective (M.val a) (Finite.injective_iff_bijective.1 (M.property.1 a))
      refine ⟨fun i => ((card_le_card (t := univ.image fun a => M.val a i) fun j hj => by obtain ⟨a, ha⟩ := mu.mp (mem_filter.mp hj).2; exact mem_image.mpr ⟨a, mem_univ _, ha⟩).trans (by simpa [Fintype.card_fin] using (card_image_le (s := (univ : Finset (Fin r))) (f := fun a => M.val a i)))).trans (by omega),
        fun j => ((card_le_card (t := univ.image fun a => (pR a).symm j) fun i hi => by obtain ⟨a, ha⟩ := mu.mp (mem_filter.mp hi).2; exact mem_image.mpr ⟨a, mem_univ _, (pR a).symm_apply_eq.mpr ha.symm⟩).trans (by simpa [Fintype.card_fin] using (card_image_le (s := (univ : Finset (Fin r))) (f := fun a => (pR a).symm j)))).trans (by omega)⟩
    have bds (M : Rect r n) := by simpa only [uc] using bd_bds hn (used M) (us M)
    let eqv : Rect (r + 1) n ≃ Σ T : Rect r n, ↥(avoids (used T)) := {
      toFun := fun M => ⟨⟨fun a => M.val a.succ, fun a => M.property.1 _, fun i => (M.property.2 i).comp (Fin.succ_injective _)⟩,
        Equiv.ofBijective (M.val 0) (Finite.injective_iff_bijective.1 (M.property.1 0)),
        mem_filter.mpr ⟨mem_univ _, fun i h => by obtain ⟨a, ha⟩ := mu.mp h; exact Fin.succ_ne_zero a (M.property.2 i ha)⟩⟩
      invFun := fun ⟨M, p, hp⟩ => ⟨Fin.cons (α := fun _ => Fin n → Fin n) (p : Fin n → Fin n) M.val,
        fun a => by cases a using Fin.cases with | zero => exact p.injective | succ a => exact M.property.1 a,
        fun i => by
          have he : (fun a => Fin.cons (α := fun _ => Fin n → Fin n) (p : Fin n → Fin n) M.val a i) = Fin.cons (p i) (fun a => M.val a i) := by
            funext a; cases a using Fin.cases <;> rfl
          rw [he, Fin.cons_injective_iff]; exact ⟨fun ⟨a, ha⟩ => (mem_filter.mp hp).2 i (mu.mpr ⟨a, ha⟩), M.property.2 i⟩⟩
      left_inv := fun M => Subtype.ext (funext fun a => by cases a using Fin.cases <;> rfl)
      right_inv := fun ⟨_, _, _⟩ => Sigma.ext rfl (heq_of_eq (Subtype.ext (Equiv.ext fun _ => rfl))) }
    have hrec : (L (r + 1) n : ℝ) = ∑ M : Rect r n, ((avoids (used M)).card : ℝ) := by
      unfold L; rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]; simp
    have cR : (Fintype.card (Rect r n) : ℝ) = L r n := by rw [L, Nat.card_eq_fintype_card]
    have l : (L r n : ℝ) * (n.factorial * lo n k ^ (n * r)) ≤ L (r + 1) n := by
      rw [hrec, ← cR]; simpa using sum_le_sum (s := (univ : Finset (Rect r n))) fun M _ => (bds M).1
    have u : (L (r + 1) n : ℝ) ≤ L r n * (n.factorial * hi n k ^ (n * r)) := by
      rw [hrec, ← cR]; simpa using sum_le_sum (s := (univ : Finset (Rect r n))) fun M _ => (bds M).2
    have e : n * (r + 1).choose 2 = n * r.choose 2 + n * r := by rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    simp only [e, pow_add, pow_succ]
    exact ⟨calc _ = ((n.factorial : ℝ) ^ r * lo n k ^ (n * r.choose 2)) * (n.factorial * lo n k ^ (n * r)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right lh (mul_nonneg (by positivity) (pow_nonneg hlnn _))).trans l,
      calc _ ≤ ((n.factorial : ℝ) ^ r * hi n k ^ (n * r.choose 2)) * (n.factorial * hi n k ^ (n * r)) :=
          u.trans (mul_le_mul_of_nonneg_right uh (mul_nonneg (by positivity) (pow_nonneg hhnn _)))
        _ = _ := by ring⟩

private lemma rat_bds {n k : ℕ} (hn : 10 * (k + 1) ≤ n) :
    Real.exp (-(4 * ((k : ℝ) + 1) ^ 3 / n)) ≤ (L k n : ℝ) / (Real.exp (-(k.choose 2 : ℝ)) * (n.factorial : ℝ) ^ k) ∧
    (L k n : ℝ) / (Real.exp (-(k.choose 2 : ℝ)) * (n.factorial : ℝ) ^ k) ≤ Real.exp (4 * ((k : ℝ) + 1) ^ 3 / n) := by
  have h : 10 * ((k : ℝ) + 1) ≤ n := by exact_mod_cast hn
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hp : 0 < (n : ℝ) := by linarith
  have d : 0 < (n : ℝ) - 2 * k - 1 := by linarith
  have pl : 0 < lo n k := sub_pos.mpr ((div_lt_one (by linarith : 0 < (n : ℝ) - 2 * k)).2 (by linarith))
  have pu : 0 < hi n k := sub_pos.mpr ((div_lt_one (by positivity : 0 < (n : ℝ) ^ 2 + n)).2 (by nlinarith [sq_nonneg (n : ℝ)]))
  have ll : -(4 * ((k : ℝ) + 1) / n) ≤ 1 + n * Real.log (lo n k) := by
    have e : 1 - (lo n k)⁻¹ = -1 / ((n : ℝ) - 2 * k - 1) := by
      unfold lo at pl ⊢
      have h1 : (n : ℝ) - 2 * k ≠ 0 := by linarith
      field_simp [h1, pl.ne', d.ne']; ring
    have lower := e ▸ Real.one_sub_inv_le_log_of_pos pl
    calc _ ≤ -((2 * (k : ℝ) + 1) / (n - 2 * (k : ℝ) - 1)) := neg_le_neg ((div_le_div_iff₀ d hp).2 (by nlinarith [mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ 2 * (n - 2 * (k : ℝ) - 1) by linarith) (show 0 ≤ 2 * (k : ℝ) + 1 by positivity)]))
      _ = 1 + (n : ℝ) * (-1 / (n - 2 * (k : ℝ) - 1)) := by field_simp [d.ne']; ring
      _ ≤ _ := by gcongr
  have lu : 1 + n * Real.log (hi n k) ≤ 4 * ((k : ℝ) + 1) / n := calc
    _ ≤ 1 + (n : ℝ) * (hi n k - 1) := by gcongr; exact Real.log_le_sub_one_of_pos pu
    _ = (2 * (k : ℝ) + 3) / (n + 1) := by unfold hi; field_simp <;> ring
    _ ≤ _ := (div_le_div_iff₀ (by positivity) hp).2 (by nlinarith [mul_nonneg hp.le hk])
  let C : ℝ := k.choose 2; let A : ℝ := (n.factorial : ℝ) ^ k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc2 : C ≤ (k : ℝ) ^ 2 := by dsimp [C]; exact_mod_cast Nat.choose_le_pow k 2
  have hE : C * (4 * ((k : ℝ) + 1) / n) ≤ 4 * ((k : ℝ) + 1) ^ 3 / n := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hc2 (show 0 ≤ 4 * ((k : ℝ) + 1) by positivity), sq_nonneg (k : ℝ)]) hp.le
  have pwr (x : ℝ) (hx : 0 < x) : Real.exp (C * (1 + n * Real.log x)) = x ^ (n * k.choose 2) / Real.exp (-C) := by
    rw [show C * (1 + n * Real.log x) = (n * k.choose 2 : ℕ) * Real.log x + C by dsimp [C]; push_cast; ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_log hx, Real.exp_neg, div_inv_eq_mul]
  obtain ⟨l, u⟩ := rect_bds hn k le_rfl
  have den : 0 < Real.exp (-C) * A := mul_pos (Real.exp_pos _) (by dsimp [A]; positivity)
  exact ⟨calc _ ≤ Real.exp (C * (1 + n * Real.log (lo n k))) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left ll hC])
      _ = _ := pwr _ pl
      _ ≤ _ := (div_le_div_iff₀ (Real.exp_pos _) den).2 (by calc _ = (A * lo n k ^ (n * k.choose 2)) * Real.exp (-C) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right l (Real.exp_pos _).le),
    calc _ ≤ hi n k ^ (n * k.choose 2) / Real.exp (-C) := (div_le_div_iff₀ den (Real.exp_pos _)).2
          (by calc _ ≤ (A * hi n k ^ (n * k.choose 2)) * Real.exp (-C) := mul_le_mul_of_nonneg_right u (Real.exp_pos _).le
            _ = _ := by ring)
      _ = _ := (pwr _ pu).symm
      _ ≤ _ := Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left lu hC).trans hE)⟩

theorem OMA.solution : type_of% @Erdos725.erdos_725.variants.yamamoto := by
  intro δ hδ k hk
  have hk0 : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ (Eventually.of_forall fun _ => by positivity)
      (by filter_upwards [hk, eventually_ge_atTop 1] with n h hn
          have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          refine (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).2 ?_
          rw [sub_eq_add_neg, Real.rpow_add hp] at h; simpa [mul_comm] using h.le)
  have hrec : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_neg, one_div] using (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 3 : ℝ))).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Tendsto (fun n : ℕ => ((k n : ℝ) + 1) ^ 3 / n) atTop (𝓝 0) := by
    have h3 := (hk0.add hrec).pow 3; rw [zero_add, show (0 : ℝ) ^ 3 = 0 by norm_num] at h3
    refine h3.congr' (Eventually.of_forall fun n => ?_)
    rw [← add_div, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hsm : ∀ᶠ n in atTop, 10 * (k n + 1) ≤ n := by
    filter_upwards [hc.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 10), eventually_ge_atTop 1] with n h hn
    have h' := (div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega) : 0 < (n : ℝ))).mp h
    have hs : (k n : ℝ) + 1 ≤ ((k n : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg (k n : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) (k n)) 3]
    exact_mod_cast (show 10 * ((k n : ℝ) + 1) ≤ n by linarith)
  have hE : Tendsto (fun n : ℕ => 4 * ((k n : ℝ) + 1) ^ 3 / n) atTop (𝓝 0) := by simpa only [mul_zero, mul_div_assoc] using hc.const_mul 4
  exact (isEquivalent_iff_tendsto_one (Eventually.of_forall fun n => by positivity)).2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp hE.neg)
      (by simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp hE)
      (hsm.mono fun _ hn => (rat_bds hn).1) (hsm.mono fun _ hn => (rat_bds hn).2))
