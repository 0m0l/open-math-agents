import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Double-star matching rotations and the weighted incidence form.
Source of the flower construction: merged reduction Erdos19.erdos_19.R1.H2.R1.H2.R1.H2.R1.H2.R1, Apache-2.0. -/
namespace DoubleStar
open Finset
open scoped Classical

private def cluster {α : Type*} {m : ℕ} (L R : Fin m → α) (S : Finset (Fin m))
    (z A : α) : Prop := A = z ∨ ∃ a ∈ S, A = L a ∨ A = R a

private lemma stays {α : Type*} {C : α → Prop} {e : Equiv.Perm α}
    (fix : ∀ a, ¬ C a → e a = a) {a : α} (ha : C a) : C (e a) := by
  by_contra hn
  have h : e a = a := e.injective (fix _ hn)
  exact hn (h.symm ▸ ha)

private theorem rotate {n m : ℕ} (L R : Fin m → Finset (Fin n))
    (il : Function.Injective L) (ir : Function.Injective R) (sep : ∀ a b, L a ≠ R b)
    (mat : ∀ a, Disjoint (L a) (R a)) (S : Finset (Fin m)) (c : Fin m)
    (hc : c ∈ S) (hsize : 2 ≤ S.card) (z : Finset (Fin n))
    (fresh : ∀ a, L a ≠ z ∧ R a ≠ z) (root : ∀ a ∈ S, Disjoint z (R a))
    (star : ∀ a ∈ S, a ≠ c → Disjoint (L c) (L a))
    (A : Finset (Fin n)) (hA : cluster L R S z A) :
    ∃ e : Equiv.Perm (Finset (Fin n)), e z = A ∧
      (∀ v, ¬ cluster L R S z v → e v = v) ∧ ∀ k, Disjoint (e (L k)) (e (R k)) := by
  classical
  rcases hA with rfl | ⟨a, ha, rfl | rfl⟩
  · exact ⟨Equiv.refl _, rfl, fun _ _ => rfl, mat⟩
  · refine ⟨Equiv.swap z (L a), Equiv.swap_apply_left .., ?_, ?_⟩
    · intro v hv
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hv (Or.inl h))
        (fun h => hv (Or.inr ⟨a, ha, Or.inl h⟩))
    · intro k
      rw [Equiv.swap_apply_of_ne_of_ne (fresh k).2 (sep a k).symm]
      by_cases hk : k = a
      · subst k
        simpa using root a ha
      · rw [Equiv.swap_apply_of_ne_of_ne (fresh k).1 (il.ne hk)]
        exact mat k
  · obtain ⟨b, hb, hba, hdis⟩ :
        ∃ b ∈ S, b ≠ a ∧ Disjoint (L a) (L b) := by
      by_cases h : a = c
      · subst a
        obtain ⟨b,hb,hn⟩ := S.exists_mem_ne (by omega) c
        exact ⟨b,hb,hn,star b hb hn⟩
      · exact ⟨c,hc,Ne.symm h,(star a ha h).symm⟩
    let e := (Equiv.swap z (L b)).trans (Equiv.swap (L b) (R a))
    refine ⟨e, by simp [e], ?_, ?_⟩
    · intro v hv
      have h₁ : v ≠ z := fun h => hv (Or.inl h)
      have h₂ : v ≠ L b := fun h => hv (Or.inr ⟨b,hb,Or.inl h⟩)
      have h₃ : v ≠ R a := fun h => hv (Or.inr ⟨a,ha,Or.inr h⟩)
      simp [e, Equiv.swap_apply_of_ne_of_ne, h₁, h₂, h₃]
    · intro k
      have hl (hk : k ≠ b) : e (L k) = L k := by
        simp [e, Equiv.swap_apply_of_ne_of_ne, (fresh k).1, il.ne hk, sep k a]
      have hr (hk : k ≠ a) : e (R k) = R k := by
        simp [e, Equiv.swap_apply_of_ne_of_ne, (fresh k).2, (sep b k).symm, ir.ne hk]
      by_cases h : k = a
      · subst k
        rw [hl hba.symm]
        simpa [e, Equiv.swap_apply_of_ne_of_ne (fresh a).2 (sep b a).symm] using hdis
      by_cases h' : k = b
      · subst k
        rw [hr hba]
        simpa [e, Equiv.swap_apply_of_ne_of_ne (fresh b).1.symm (fresh a).2.symm] using root b hb
      · rw [hl h', hr h]
        exact mat k

end DoubleStar
namespace DoubleStar
open Finset
open scoped Classical

private theorem no_cross {n m : ℕ} (K : Finset (Finset (Fin n))) (L R : Fin m → Finset (Fin n))
    (lk : ∀ i, L i ∈ K) (rk : ∀ i, R i ∈ K)
    (il : Function.Injective L) (ir : Function.Injective R) (sep : ∀ a b, L a ≠ R b)
    (mat : ∀ a, Disjoint (L a) (R a))
    (hn : ¬ ∃ l v : Fin (m+1) → Finset (Fin n), (∀ a,l a∈K) ∧ (∀ a,v a∈K) ∧
      Function.Injective l ∧ Function.Injective v ∧ (∀ a b,l a≠v b) ∧ ∀ a,Disjoint (l a) (v a))
    (P Q : Finset (Fin m)) (hpq : Disjoint P Q) (i j : Fin m) (hi : i ∈ P) (hj : j ∈ Q)
    (hp : 2 ≤ P.card) (hq : 2 ≤ Q.card) (x y : Finset (Fin n)) (hx : x ∈ K) (hy : y ∈ K)
    (xy : x ≠ y) (fresh : ∀ h,L h≠ x ∧ R h≠ x ∧ L h≠ y ∧ R h≠ y)
    (sp : ∀ a ∈ P, a ≠ i → Disjoint (L i) (L a))
    (sq : ∀ a ∈ Q, a ≠ j → Disjoint (L j) (L a))
    (rp : ∀ a ∈ P, Disjoint x (R a)) (rq : ∀ a ∈ Q, Disjoint y (R a))
    {A B : Finset (Fin n)} (ha : cluster L R P x A) (hb : cluster L R Q y B) :
    ¬ Disjoint A B := by
  classical
  intro hab
  have apart (v) (hpv : cluster L R P x v) (hqv : cluster L R Q y v) : False := by
    have hidx := Finset.disjoint_left.mp hpq
    rcases hpv with rfl | ⟨a, ha, rfl | rfl⟩ <;>
      rcases hqv with eq | ⟨b, hb, eq | eq⟩ <;> grind
  obtain ⟨e, he, ef, em⟩ := rotate L R il ir sep mat P i hi hp x
    (fun k => ⟨(fresh k).1, (fresh k).2.1⟩) rp sp _ ha
  obtain ⟨f, hf, ff, fm⟩ := rotate L R il ir sep mat Q j hj hq y
    (fun k => (fresh k).2.2) rq sq _ hb
  let g := e.trans f
  have gx : g x = A := by
    change f (e x) = _
    rw [he, ff A (apart A ha)]
  have gy : g y = B := by
    change f (e y) = _
    rw [ef y (fun hy' => apart y hy' (Or.inl rfl)), hf]
  have inK (S : Finset (Fin m)) (z : Finset (Fin n)) (hz : z ∈ K)
      {v} (hv : cluster L R S z v) : v ∈ K := by
    rcases hv with rfl | ⟨k, _, rfl | rfl⟩
    exacts [hz, lk k, rk k]
  have home {v} (hv : v ∈ K) : g v ∈ K := by
    have ev : e v ∈ K := by
      by_cases h : cluster L R P x v
      · exact inK P x hx (stays ef h)
      · rwa [ef v h]
    change f (e v) ∈ K
    by_cases h : cluster L R Q y (e v)
    · exact inK Q y hy (stays ff h)
    · rwa [ff _ h]
  have good (k) : Disjoint (g (L k)) (g (R k)) := by
    change Disjoint (f (e (L k))) (f (e (R k)))
    by_cases hk : k ∈ P
    · have hl := stays ef (show cluster L R P x (L k) from Or.inr ⟨k,hk,Or.inl rfl⟩)
      have hr := stays ef (show cluster L R P x (R k) from Or.inr ⟨k,hk,Or.inr rfl⟩)
      rw [ff _ (apart _ hl), ff _ (apart _ hr)]
      exact em k
    · have hl : ¬ cluster L R P x (L k) := by
        rintro (eq | ⟨t,ht,eq | eq⟩) <;> grind
      have hr : ¬ cluster L R P x (R k) := by
        rintro (eq | ⟨t,ht,eq | eq⟩) <;> grind
      rw [ef _ hl, ef _ hr]
      exact fm k
  let u : Fin (m+1) → Finset (Fin n) := Fin.cons x L
  let v : Fin (m+1) → Finset (Fin n) := Fin.cons y R
  have ui : Function.Injective u :=
    Fin.cons_injective_of_injective (fun ⟨k,h⟩ => (fresh k).1 h) il
  have vi : Function.Injective v :=
    Fin.cons_injective_of_injective (fun ⟨k,h⟩ => (fresh k).2.2.2 h) ir
  apply hn
  refine ⟨g ∘ u, g ∘ v, fun k => home (Fin.cases (motive := fun k => u k ∈ K) hx lk k),
    fun k => home (Fin.cases (motive := fun k => v k ∈ K) hy rk k),
    g.injective.comp ui, g.injective.comp vi, ?_, ?_⟩
  · intro a b h
    have h' : u a = v b := g.injective h
    revert h'
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    exacts [xy, fun h => (fresh b).2.1 h.symm, (fresh a).2.2.1, sep a b]
  · refine Fin.cases ?_ good
    change Disjoint (g x) (g y)
    rwa [gx, gy]

end DoubleStar
namespace DoubleStar
open Finset
open scoped Classical

private abbrev Lift (n : ℕ) := (Fin n → ℝ) × ℝ

private noncomputable def form {n : ℕ} (u v : Lift n) : ℝ :=
  dotProduct u.1 v.1 - u.2*v.2

private lemma form_comm {n : ℕ} (u v : Lift n) : form u v = form v u := by
  simp only [form, dotProduct_comm u.1 v.1, mul_comm u.2 v.2]

private lemma form_add {n : ℕ} (u v t : Lift n) : form u (v+t) = form u v + form u t := by
  simp [form, dotProduct_add, mul_add]
  ring

private lemma add_form {n : ℕ} (u v t : Lift n) : form (u+v) t = form u t + form v t := by
  rw [form_comm, form_add, form_comm t u, form_comm t v]

private lemma form_sum {n : ℕ} {ι : Type*} (u : Lift n) (S : Finset ι) (f : ι → Lift n) :
    form u (∑ i ∈ S, f i) = ∑ i ∈ S, form u (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [form]
  | insert a S ha ih => simp [ha, form_add, ih]

private lemma sum_form {n : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Lift n) (u : Lift n) :
    form (∑ i ∈ S, f i) u = ∑ i ∈ S, form (f i) u := by
  rw [form_comm, form_sum]
  exact sum_congr rfl fun i _ => form_comm _ _

private noncomputable def atom {n : ℕ} (w : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    Lift n := (fun p => if p ∈ A then w A else 0, w A)

private lemma atom_form {n : ℕ} (w u : Finset (Fin n) → ℝ) (A B : Finset (Fin n)) :
    form (atom w A) (atom u B) = ((A ∩ B).card - (1 : ℝ)) * w A * u B := by
  classical
  have h (i : Fin n) :
      (if i ∈ A then w A else 0) * (if i ∈ B then u B else 0) =
        if i ∈ A ∩ B then w A * u B else 0 := by
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha,hb]
  have hs : (univ.filter fun p => p ∈ A ∧ p ∈ B) = A ∩ B := by ext; simp
  simp [form, atom, dotProduct, h, ← Finset.sum_filter, hs]
  ring

private lemma form_index {n : ℕ} (u v : Lift n) (h : form u v = 0)
    (hu : form u u < 0) (hv : form v v < 0) : False := by
  have pos (t : Fin n → ℝ) : 0 ≤ dotProduct t t :=
    sum_nonneg fun i _ => mul_self_nonneg (t i)
  have d (w : Lift n) (hw : form w w < 0) : w.2 ≠ 0 := by
    intro hz
    simp [form,hz] at hw
    exact (pos _).not_gt hw
  have cert := pos (v.2 • u.1 - u.2 • v.1)
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_comm v.1 u.1] at cert
  have a := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (d v hv)) hu
  have b := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (d u hu)) hv
  unfold form at a b h
  rw [sub_eq_zero.mp h] at cert
  nlinarith only [a,b,cert]

private noncomputable def bouquet {n m : ℕ} (L R : Fin m → Finset (Fin n))
    (S : Finset (Fin m)) (z : Finset (Fin n)) (w : Finset (Fin n) → ℝ) : Lift n :=
  atom w z + ∑ k ∈ S, (atom w (L k) + atom w (R k))

end DoubleStar
namespace DoubleStar
open Finset
open scoped Classical

private lemma sum_self_bound {n : ℕ} {ι : Type*} (T : Finset ι) (v : ι → Lift n)
    (h : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → form (v i) (v j) ≤ 0) :
    form (∑ i ∈ T, v i) (∑ i ∈ T, v i) ≤ ∑ i ∈ T, form (v i) (v i) := by
  classical
  rw [sum_form]
  apply sum_le_sum
  intro i hi
  rw [form_sum, ← T.sum_erase_add _ hi]
  exact add_le_of_nonpos_left (sum_nonpos fun j hj =>
    h i hi j (mem_of_mem_erase hj) (Ne.symm (ne_of_mem_erase hj)))

private theorem budget {n m : ℕ} (K : Finset (Finset (Fin n))) (L R : Fin m → Finset (Fin n))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (lk : ∀ a, L a ∈ K) (rk : ∀ a, R a ∈ K) (il : Function.Injective L)
    (ir : Function.Injective R) (apart : ∀ a b, L a ≠ R b) (mat : ∀ a, Disjoint (L a) (R a))
    (S : Finset (Fin m)) (c : Fin m) (hc : c ∈ S) (z : Finset (Fin n)) (hz : z ∈ K)
    (fresh : ∀ k, L k ≠ z) (root : ∀ k ∈ S, Disjoint z (R k))
    (star : ∀ h ∈ S, h ≠ c → Disjoint (L c) (L h))
    (w : Finset (Fin n) → ℝ) (hw : ∀ A, 0 ≤ w A)
    (good : 0 ≤ form (bouquet L R S z w) (bouquet L R S z w)) :
    2*(∑ h∈S,(w z+w (L h))*w (R h))+2*w (L c)*(∑ h∈S.erase c,w (L h)) ≤
        ((z.card:ℝ)-1)*w z^2+(∑ h∈S,((((L h).card:ℝ)-1)*w (L h)^2+(((R h).card:ℝ)-1)*w (R h)^2)) := by
  classical
  let v k := atom w (L k) + atom w (R k)
  let d (A : Finset (Fin n)) := ((A.card : ℝ) - 1) * w A ^ 2
  have diag (A) : form (atom w A) (atom w A) = d A := by
    simp [atom_form, d, sq, mul_assoc]
  have off {A B} (ha : A ∈ K) (hb : B ∈ K) (ne : A ≠ B) :
      form (atom w A) (atom w B) ≤ 0 := by
    rw [atom_form]
    have h : ((A ∩ B).card : ℝ) ≤ 1 := by exact_mod_cast linear _ ha _ hb ne
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hw _)) (hw _)
  have dis {A B} (hd : Disjoint A B) : form (atom w A) (atom w B) = - (w A * w B) := by
    simp [atom_form, Finset.disjoint_iff_inter_eq_empty.mp hd]
  have two (a b : Lift n) :
      form (a+b) (a+b) = form a a + 2 * form a b + form b b := by
    simp only [add_form, form_add, form_comm b a]
    ring
  have vd (k) : form (v k) (v k) = d (L k) + d (R k) - 2*w (L k)*w (R k) := by
    dsimp only [v]
    rw [two, diag, diag, dis (mat k)]
    ring
  have vo {i j} (hn : i ≠ j) : form (v i) (v j) ≤ 0 := by
    simp only [v, add_form, form_add]
    linarith only [off (lk i) (lk j) (il.ne hn), off (rk i) (rk j) (ir.ne hn),
      off (lk i) (rk j) (apart i j), off (rk i) (lk j) (Ne.symm (apart j i))]
  have vc {j} (hj : j ∈ S.erase c) : form (v c) (v j) ≤ -(w (L c) * w (L j)) := by
    have ne := ne_of_mem_erase hj
    simp only [v, add_form, form_add, dis (star _ (mem_of_mem_erase hj) ne)]
    linarith only [off (rk c) (rk j) (ir.ne (Ne.symm ne)), off (lk c) (rk j) (apart c j),
      off (rk c) (lk j) (Ne.symm (apart j c))]
  have vz {k} (hk : k ∈ S) : form (atom w z) (v k) ≤ -(w z * w (R k)) := by
    simp only [v, form_add, dis (root k hk)]
    linarith only [off hz (lk k) (Ne.symm (fresh k))]
  have zsum : form (atom w z) (∑ k ∈ S, v k) ≤ - ∑ k ∈ S, w z * w (R k) := by
    rw [form_sum, ← sum_neg_distrib]
    exact sum_le_sum fun _ hk => vz hk
  have csum : form (v c) (∑ k ∈ S.erase c, v k) ≤ - (w (L c) * ∑ k ∈ S.erase c, w (L k)) := by
    rw [form_sum, mul_sum, ← sum_neg_distrib]
    exact sum_le_sum fun _ hk => vc hk
  have rest := sum_self_bound (S.erase c) v (fun _ _ _ _ h => vo h)
  have esum : form (∑ k ∈ S, v k) (∑ k ∈ S, v k) ≤
      (∑ k ∈ S, form (v k) (v k)) - 2 * w (L c) * ∑ k ∈ S.erase c, w (L k) := by
    rw [← S.add_sum_erase v hc, two, ← S.add_sum_erase (fun k => form (v k) (v k)) hc]
    linarith only [rest,csum]
  change 0 ≤ form (atom w z + ∑ k ∈ S, v k) (atom w z + ∑ k ∈ S, v k) at good
  rw [two, diag] at good
  simp only [vd, sum_sub_distrib, mul_assoc, ← mul_sum] at esum
  change _ ≤ d z + ∑ k ∈ S, (d (L k) + d (R k))
  simp only [add_mul, sum_add_distrib]
  simp only [sum_add_distrib] at esum
  linarith only [good,zsum,esum]

end DoubleStar
namespace DoubleStar
open Finset
open scoped Classical

private theorem bouquet_zero {n m : ℕ} (L R : Fin m → Finset (Fin n)) (S : Finset (Fin m))
    (z : Finset (Fin n)) (w : Finset (Fin n) → ℝ) (t : Lift n)
    (h : ∀ A, cluster L R S z A → form (atom w A) t = 0) :
    form (bouquet L R S z w) t = 0 := by
  rw [bouquet, add_form, sum_form, h z (Or.inl rfl), zero_add]
  apply sum_eq_zero
  intro a ha
  rw [add_form, h (L a) (Or.inr ⟨a,ha,Or.inl rfl⟩),
    h (R a) (Or.inr ⟨a,ha,Or.inr rfl⟩), zero_add]

end DoubleStar

open DoubleStar Finset

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n m K L R linear lk rk il ir sep mat hn P Q i j hx hy hpq hi hj hp hq sp sq
    hxK hyK fresh rp rq xy
  have cross := @no_cross n m K L R lk rk il ir sep mat hn P Q hpq i j hi hj hp hq
    hx hy hxK hyK xy fresh sp sq rp rq
  have inK {S : Finset (Fin m)} {z A} (hz : z ∈ K) (ha : cluster L R S z A) : A ∈ K := by
    rcases ha with rfl | ⟨k, _, rfl | rfl⟩
    exacts [hz, lk k, rk k]
  have meet {A B} (ha : cluster L R P hx A) (hb : cluster L R Q hy B) :
      (A ∩ B).card = 1 := by
    have ne : A ≠ B := by
      rintro rfl
      have no := Finset.disjoint_left.mp hpq
      rcases ha with rfl | ⟨a,ha,rfl | rfl⟩ <;>
        rcases hb with eq | ⟨b,hb,eq | eq⟩ <;> grind
    have upper := linear A (inK hxK ha) B (inK hyK hb) ne
    have lower := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (cross ha hb))
    omega
  have orth (w u : Finset (Fin n) → ℝ) :
      form (bouquet L R P hx w) (bouquet L R Q hy u) = 0 := by
    apply bouquet_zero
    intro A ha
    rw [form_comm]
    apply bouquet_zero
    intro B hb
    rw [form_comm, atom_form, meet ha hb]
    norm_num
  by_cases good : ∀ w, 0 ≤ form (bouquet L R P hx w) (bouquet L R P hx w)
  · exact ⟨P, i, hx, Or.inl ⟨rfl,rfl,rfl⟩, hi, fun w hw =>
      budget K L R linear lk rk il ir sep mat P i hi hx hxK (fun k => (fresh k).1)
        rp sp w hw (good w)⟩
  · push Not at good
    obtain ⟨w, hw⟩ := good
    refine ⟨Q, j, hy, Or.inr ⟨rfl,rfl,rfl⟩, hj, ?_⟩
    intro u hu
    apply budget K L R linear lk rk il ir sep mat Q j hj hy hyK (fun k => (fresh k).2.2.1)
      rq sq u hu
    exact le_of_not_gt (fun bad => form_index _ _ (orth w u) hw bad)
