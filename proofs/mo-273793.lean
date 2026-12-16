import OMAStatements.S_mo_273793
import Mathlib

-- Problem: mo-273793
-- Upstream: https://mathoverflow.net/questions/273793
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace K273793
open OMA.S_mo_273793

lemma sumLt_range (m : Nat) (f : Nat → Int) : sumLt m f = ∑ r ∈ Finset.range m, f r := by
  induction m with
  | zero => simp [sumLt]
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma sumLt_fin (k : Nat) (g : Fin k → Int) :
    sumLt k (fun r => if h : r < k then g ⟨r, h⟩ else 0) = ∑ r : Fin k, g r := by
  rw [sumLt_range, Finset.sum_range]
  exact Finset.sum_congr rfl (fun i _ => by simp)

lemma diff_eq {k : Nat} (c : (Fin k → Bool) → Int) (J : Fin k → Bool) :
    koszulDiff c J = ∑ r : Fin k,
      if J r then 0 else signBit (countLt r.1 J) * c (insertBit J r) :=
  sumLt_fin k (fun r => if J r then 0 else signBit (countLt r.1 J) * c (insertBit J r))

lemma phi_eq {k : Nat} (c : (Fin k → Bool) → Int) :
    phi1 c = ∑ r : Fin k, c (insertBit emptyBit r) :=
  sumLt_fin k (fun r => c (insertBit emptyBit r))

lemma count_insert {k : Nat} (I : Fin k → Bool) (r : Fin k) (hr : I r = false) (m : Nat) :
    countLt m (insertBit I r) = countLt m I + if r.1 < m then 1 else 0 := by
  induction m with
  | zero => simp [countLt]
  | succ m ih =>
    simp only [countLt, ih]
    by_cases hm : m < k
    · by_cases he : (⟨m, hm⟩ : Fin k) = r
      · subst he
        simp [insertBit, hr, hm]
      · have hne : r.1 ≠ m := fun h => he (Fin.ext h.symm)
        have hiff : r.1 < m + 1 ↔ r.1 < m := by omega
        simp only [hm, dif_pos, insertBit, he, if_false, hiff]
        omega
    · have h1 : r.1 < m := by have := r.2; omega
      have h2 : r.1 < m + 1 := by omega
      simp [hm, h1, h2]

lemma count_zero {k : Nat} (I : Fin k → Bool) (m : Nat) (h : countLt m I = 0) :
    ∀ i : Fin k, i.1 < m → I i = false := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    simp only [countLt] at h
    by_cases him : i.1 = m
    · have hm : m < k := him ▸ i.2
      have he : (⟨m, hm⟩ : Fin k) = i := Fin.ext him.symm
      rw [dif_pos hm, he] at h
      cases hI : I i
      · rfl
      · simp [hI] at h
    · exact ih (by omega) i (by omega)

lemma count_empty {k : Nat} (m : Nat) : countLt m (emptyBit : Fin k → Bool) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [countLt, ih, emptyBit]

lemma eq_empty {k : Nat} (I : Fin k → Bool) (h : countLt k I = 0) : I = emptyBit :=
  funext fun i => count_zero I k h i i.2

lemma sign_succ (n : Nat) : signBit (n + 1) = - signBit n := by
  unfold signBit
  split_ifs <;> first | omega | rfl

lemma sign_sq (n : Nat) : signBit n * signBit n = 1 := by
  unfold signBit
  split_ifs <;> rfl

lemma insert_comm {k : Nat} (I : Fin k → Bool) (r s : Fin k) :
    insertBit (insertBit I r) s = insertBit (insertBit I s) r := by
  funext i
  simp only [insertBit]
  split_ifs <;> rfl

lemma sign_swap {k : Nat} (I : Fin k → Bool) (r s : Fin k) (hr : I r = false)
    (hs : I s = false) (hrs : r ≠ s) :
    signBit (countLt r.1 I) * signBit (countLt s.1 (insertBit I r)) =
    - (signBit (countLt s.1 I) * signBit (countLt r.1 (insertBit I s))) := by
  rw [count_insert I r hr, count_insert I s hs]
  have hne : r.1 ≠ s.1 := fun h => hrs (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (by omega), sign_succ, Nat.add_zero]; ring
  · rw [if_neg (by omega), if_pos h, sign_succ, Nat.add_zero]; ring

lemma insert_ne {k : Nat} (I : Fin k → Bool) (r s : Fin k) (h : s ≠ r) :
    insertBit I r s = I s := by simp [insertBit, h]

lemma insert_self {k : Nat} (I : Fin k → Bool) (r : Fin k) :
    insertBit I r r = true := by simp [insertBit]

lemma dd {k : Nat} (c : (Fin k → Bool) → Int) (I : Fin k → Bool) :
    koszulDiff (koszulDiff c) I = 0 := by
  let T : Fin k → Fin k → Int := fun r s =>
    if I r then 0 else if insertBit I r s then 0 else
      signBit (countLt r.1 I) * (signBit (countLt s.1 (insertBit I r)) *
        c (insertBit (insertBit I r) s))
  have h1 : koszulDiff (koszulDiff c) I = ∑ r, ∑ s, T r s := by
    rw [diff_eq]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    by_cases hr : I r = true
    · simp [T, hr]
    · rw [if_neg hr, diff_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      simp only [T, if_neg hr, mul_ite, mul_zero]
  have h2 : ∀ r s, T r s = - T s r := by
    intro r s
    by_cases hrs : r = s
    · subst hrs
      simp [T, insert_self]
    · cases hr : I r <;> cases hs : I s <;>
        simp [T, hr, hs, insert_ne I r s (Ne.symm hrs), insert_ne I s r hrs]
      rw [insert_comm I s r, ← mul_assoc, ← mul_assoc, sign_swap I r s hr hs hrs]
      ring
  have h3 : ∑ r, ∑ s, T r s = - ∑ r, ∑ s, T r s := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun s _ => h2 s r)
  rw [h1]; omega

lemma supp {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X) (p : Nat)
    (c : (Fin k → Bool) → Int) (hc : SupportOk Y x (p + 1) c) :
    SupportOk Y x p (koszulDiff c) := by
  intro J hJ
  rw [diff_eq] at hJ
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  cases hJr : J r
  · have hn : c (insertBit J r) ≠ 0 := by
      intro h; apply hr; simp [h]
    obtain ⟨h1, h2⟩ := hc _ hn
    rw [count_insert J r hJr, if_pos r.2] at h1
    refine ⟨by omega, fun i hi => h2 i ?_⟩
    simp [insertBit, hi]
  · simp [hJr] at hr

def del {k : Nat} (I : Fin k → Bool) (r : Fin k) : Fin k → Bool :=
  fun i => if i = r then false else I i

lemma insert_del {k : Nat} (I : Fin k → Bool) (r : Fin k) (h : I r = true) :
    insertBit (del I r) r = I := by
  funext i
  by_cases hi : i = r
  · subst hi; simp [insertBit, h]
  · simp [insertBit, del, hi]

lemma del_insert {k : Nat} (I : Fin k → Bool) (r : Fin k) (h : I r = false) :
    del (insertBit I r) r = I := by
  funext i
  by_cases hi : i = r
  · subst hi; simp [del, h]
  · simp [insertBit, del, hi]

lemma del_self {k : Nat} (I : Fin k → Bool) (r : Fin k) : del I r r = false := by simp [del]

def hom {k : Nat} (q : Fin k) (c : (Fin k → Bool) → Int) (I : Fin k → Bool) : Int :=
  if I q then signBit (countLt q.1 I) * c (del I q) else 0

lemma hom_insert {k : Nat} (q : Fin k) (c : (Fin k → Bool) → Int) (J : Fin k → Bool)
    (h : J q = false) : hom q c (insertBit J q) = signBit (countLt q.1 J) * c J := by
  unfold hom
  rw [if_pos (insert_self J q), del_insert J q h, count_insert J q h, if_neg (lt_irrefl _),
    Nat.add_zero]

lemma hom_supp {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X) (p : Nat) (q : Fin k)
    (hq : ¬ Y q x) (c : (Fin k → Bool) → Int) (hc : SupportOk Y x p c) :
    SupportOk Y x (p + 1) (hom q c) := by
  intro I hI
  cases hIq : I q
  · simp [hom, hIq] at hI
  · have hn : c (del I q) ≠ 0 := by
      intro h; apply hI; simp [hom, h]
    obtain ⟨h1, h2⟩ := hc _ hn
    constructor
    · rw [← insert_del I q hIq, count_insert _ q (del_self I q), if_pos q.2, h1]
    · intro i hi
      by_cases hiq : i = q
      · subst hiq; exact hq
      · exact h2 i (by simp [del, hiq, hi])

lemma hom_diff {k : Nat} (q : Fin k) (c : (Fin k → Bool) → Int)
    (hd : ∀ I, koszulDiff c I = 0) (J : Fin k → Bool) : koszulDiff (hom q c) J = c J := by
  cases hJ : J q
  · rw [diff_eq, Finset.sum_eq_single q]
    · rw [hom_insert q c J hJ, ← mul_assoc, sign_sq]; simp [hJ]
    · intro r _ hr
      simp [hom, insert_ne J r q (Ne.symm hr), hJ]
    · simp
  · obtain ⟨K, hK, rfl⟩ : ∃ K : Fin k → Bool, K q = false ∧ J = insertBit K q :=
      ⟨del J q, del_self J q, (insert_del J q hJ).symm⟩
    have key : koszulDiff (hom q c) (insertBit K q) =
        c (insertBit K q) - signBit (countLt q.1 K) * koszulDiff c K := by
      rw [diff_eq, diff_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
        ← Finset.add_sum_erase Finset.univ
          (fun r => if K r then 0 else signBit (countLt r.1 K) * c (insertBit K r))
          (Finset.mem_univ q)]
      simp only [insert_self, if_true, hK, Bool.false_eq_true, if_false]
      rw [mul_add, ← mul_assoc, sign_sq, zero_add, one_mul, sub_add_eq_sub_sub, sub_self,
        zero_sub, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
      rw [insert_ne K q r hrq]
      cases hKr : K r
      · have hq' : insertBit K r q = false := by rw [insert_ne K r q (Ne.symm hrq), hK]
        simp only [Bool.false_eq_true, if_false]
        rw [insert_comm K q r, hom_insert q c _ hq']
        have h := sign_swap K q r hK hKr (Ne.symm hrq)
        have e1 := sign_sq (countLt q.1 K)
        have e2 := sign_sq (countLt q.1 (insertBit K r))
        generalize signBit (countLt q.1 K) = a at *
        generalize signBit (countLt q.1 (insertBit K r)) = b at *
        generalize signBit (countLt r.1 K) = d at *
        generalize signBit (countLt r.1 (insertBit K q)) = e at *
        have h3 : e * b = - (a * d) := by
          linear_combination (a * b) * h - e * b * e1 - a * d * e2
        linear_combination c (insertBit K r) * h3
      · simp
    rw [key, hd]; simp

lemma diff_zero {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X)
    (c : (Fin k → Bool) → Int) (hc : SupportOk Y x 0 c) (I : Fin k → Bool) :
    koszulDiff c I = 0 := by
  rw [diff_eq]
  refine Finset.sum_eq_zero (fun r _ => ?_)
  cases hr : I r
  · have h0 : c (insertBit I r) = 0 := by
      by_contra h
      have h1 := (hc _ h).1
      rw [count_insert I r hr, if_pos r.2] at h1
      omega
    simp [h0]
  · simp

lemma diff_fun_zero {k : Nat} (I : Fin k → Bool) : koszulDiff (fun _ => 0) I = 0 := by
  rw [diff_eq]; simp

lemma supp_zero {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X) (p : Nat) :
    SupportOk Y x p (fun _ => 0) := fun _ h => absurd rfl h

lemma exactP {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X) (p : Nat)
    (c : (Fin k → Bool) → Int) (hp : 1 ≤ p) (hc : SupportOk Y x p c)
    (hd : ∀ I, koszulDiff c I = 0) :
    ∃ b : (Fin k → Bool) → Int, SupportOk Y x (p + 1) b ∧ ∀ I, koszulDiff b I = c I := by
  by_cases h : inInter Y x
  · refine ⟨fun _ => 0, supp_zero Y x _, fun I => ?_⟩
    rw [diff_fun_zero]
    by_contra hn
    obtain ⟨h1, h2⟩ := hc I (Ne.symm hn)
    have he : I = emptyBit := funext fun i => by
      cases hi : I i
      · rfl
      · exact absurd (h i) (h2 i hi)
    rw [he, count_empty] at h1
    omega
  · obtain ⟨q, hq⟩ := not_forall.mp h
    exact ⟨hom q c, hom_supp Y x p q hq c hc, hom_diff q c hd⟩

lemma exact0 {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X)
    (c : (Fin k → Bool) → Int) (h : ¬ inInter Y x) (hc : SupportOk Y x 0 c) :
    ∃ b : (Fin k → Bool) → Int, SupportOk Y x 1 b ∧ ∀ I, koszulDiff b I = c I := by
  obtain ⟨q, hq⟩ := not_forall.mp h
  exact ⟨hom q c, hom_supp Y x 0 q hq c hc, hom_diff q c (diff_zero Y x c hc)⟩

lemma phi_supp {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X)
    (c : (Fin k → Bool) → Int) (hc : SupportOk Y x 1 c) (h : phi1 c ≠ 0) : ¬ inInter Y x := by
  rw [phi_eq] at h
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact fun hY => (hc _ hr).2 r (insert_self _ r) (hY r)

lemma diff_phi {k : Nat} (c : (Fin k → Bool) → Int) : koszulDiff c emptyBit = phi1 c := by
  rw [diff_eq, phi_eq]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [count_empty]
  simp [emptyBit, signBit]

lemma zero_off {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X)
    (c : (Fin k → Bool) → Int) (hc : SupportOk Y x 0 c) (I : Fin k → Bool)
    (hI : I ≠ emptyBit) : c I = 0 := by
  by_contra h
  exact hI (eq_empty I (hc I h).1)

lemma ex0 {X : Type} {k : Nat} (Y : Fin k → X → Prop) (x : X) (v : Int) :
    ∃ c : (Fin k → Bool) → Int, SupportOk Y x 0 c ∧ c emptyBit = v := by
  classical
  refine ⟨fun I => if I = emptyBit then v else 0, fun I hI => ?_, if_pos rfl⟩
  by_cases h : I = emptyBit
  · subst h
    exact ⟨count_empty k, fun i hi => by simp [emptyBit] at hi⟩
  · exact absurd (if_neg h) hI

end K273793

open OMA.S_mo_273793 K273793

theorem OMA.solution : type_of% @OMA.S_mo_273793.main := by
  refine ⟨fun X k Y x p c h => supp Y x p c h, fun k c I => dd c I,
    fun X k Y x _ p c hp hc hd => exactP Y x p c hp hc hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro X k Y x _
    refine ⟨fun hY => ⟨fun b hb => ?_, fun v => ?_⟩, fun h c hc => exact0 Y x c h hc⟩
    · rw [diff_phi]
      by_contra h
      exact phi_supp Y x b hb h hY
    · obtain ⟨c, hc, hv⟩ := ex0 Y x v
      refine ⟨c, hc, hv, fun c' hc' hv' I => ?_⟩
      by_cases h : I = emptyBit
      · rw [h, hv, hv']
      · rw [zero_off Y x c hc I h, zero_off Y x c' hc' I h]
  · intro X k Y x _
    refine ⟨fun c hc h => phi_supp Y x c hc h, fun c => diff_phi c, fun c hc => ⟨?_, ?_⟩,
      fun v => ex0 Y x v⟩
    · rintro ⟨v, hv, rfl⟩
      by_cases h : inInter Y x
      · have h0 : c emptyBit = 0 := by
          by_contra hn
          exact hv hn h
        refine ⟨fun _ => 0, supp_zero Y x _, fun I => ?_⟩
        rw [diff_fun_zero]
        by_cases hI : I = emptyBit
        · rw [hI, h0]
        · rw [zero_off Y x c hc I hI]
      · exact exact0 Y x c h hc
    · rintro ⟨b, hb, hd⟩
      refine ⟨_, fun hn => ?_, rfl⟩
      rw [← hd, diff_phi] at hn
      exact phi_supp Y x b hb hn
  · intro f1 f2 z
    simp only [algKoszulD1, algKoszulD2]; ring
  · intro f _ h1 h2
    refine ⟨(1, -1), by simp [algKoszulD1], fun z hz => ?_⟩
    have h : f * z = -1 := congrArg Prod.snd hz
    have hu : IsUnit f := isUnit_iff_exists_inv.mpr ⟨-z, by linarith [mul_neg f z]⟩
    rcases Int.isUnit_iff.mp hu with h | h
    · exact h1 h
    · exact h2 h
  · intro X Z x _ c hc hd
    exact exactP (fun _ : Fin 2 => Z) x 1 c le_rfl hc hd
