import OMAStatements.S_mo_63626

open Filter Equiv Finset
open OMA.S_mo_63626
noncomputable section
namespace RandomFactors

abbrev P (n : ℕ) := Equiv.Perm (Fin n)
def moved {n : ℕ} (d : P n) := Nat.card {j : Fin n // d j ≠ j}

lemma independent {n : ℕ} (d : P n) : ∃ s : Finset (Fin n),
    (∀ j ∈ s, d j ∉ s) ∧ moved d ≤ 3*s.card := by
  classical
  let choices := (univ : Finset (Finset (Fin n))).filter (fun s ↦ ∀ j ∈ s, d j ∉ s)
  have hne : choices.Nonempty := ⟨∅,by simp [choices]⟩
  obtain ⟨s,hs,hmax⟩ := choices.exists_max_image Finset.card hne
  have hI := (mem_filter.mp hs).2
  refine ⟨s,hI,?_⟩
  let supp := univ.filter (fun j ↦ d j ≠ j)
  have hsub : supp ⊆ s ∪ s.image d ∪ s.image d.symm := by
    intro j hj
    by_contra hh
    simp only [mem_union,mem_image,not_or] at hh
    have hn : d j ≠ j := (mem_filter.mp hj).2
    have hmore : insert j s ∈ choices := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro a ha
      rcases mem_insert.mp ha with haj|ha
      · subst a
        simp only [mem_insert,not_or]
        exact ⟨hn,fun h ↦ hh.2 ⟨d j,h,d.symm_apply_apply j⟩⟩
      · simp only [mem_insert,not_or]
        exact ⟨fun h ↦ hh.1.2 ⟨a,ha,h⟩,hI _ ha⟩
    have hm := hmax _ hmore
    rw [card_insert_of_notMem hh.1.1] at hm
    omega
  have hcard : moved d = supp.card := by
    simp [moved,supp,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [hcard]
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h' := card_union_le s (s.image d)
  have h1 := card_image_le (s := s) (f := (d : Fin n → Fin n))
  have h2 := card_image_le (s := s) (f := (d.symm : Fin n → Fin n))
  omega

lemma twisted_inj {n : ℕ} (d : P n) (s : Finset (Fin n)) (hs : ∀ j ∈ s, d j ∉ s) :
    Function.Injective (fun v : Perm ↥s ↦ (Perm.ofSubtype v : P n)⁻¹ * d * Perm.ofSubtype v) := by
  classical
  intro v w he
  apply Equiv.ext
  intro x
  apply Subtype.ext
  apply d.injective
  have h := congrArg (fun t : P n ↦ t x) he
  simp only [Perm.mul_apply,← map_inv,Perm.ofSubtype_apply_coe] at h
  rw [Perm.ofSubtype_apply_of_not_mem _ (hs _ (v x).property),
    Perm.ofSubtype_apply_of_not_mem _ (hs _ (w x).property)] at h
  exact h

lemma word_last {n k : ℕ} {H : Subgroup (P n)} (g : Fin (k+1) → P n) (x : Fin (k+1) → H) :
    word g x = word (Fin.init g) (Fin.init x) *
      (g (Fin.last k) * (x (Fin.last k) : P n) * (g (Fin.last k))⁻¹) := by
  simp only [word,List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_cons,List.prod_nil,mul_one]
  rfl

lemma last_equation {n k : ℕ} {H : Subgroup (P n)} {g : Fin (k+1) → P n} {x y : Fin (k+1) → H}
    (h : word g x = word g y) :
    g (Fin.last k) * ((x (Fin.last k) : P n) * (y (Fin.last k) : P n)⁻¹) * (g (Fin.last k))⁻¹ =
    (word (Fin.init g) (Fin.init x))⁻¹ * word (Fin.init g) (Fin.init y) := by
  rw [word_last g x,word_last g y] at h
  calc
    _ = (word (Fin.init g) (Fin.init x))⁻¹ *
        (word (Fin.init g) (Fin.init x) * (g (Fin.last k) * (x (Fin.last k) : P n) * (g (Fin.last k))⁻¹)) *
        (g (Fin.last k) * (y (Fin.last k) : P n) * (g (Fin.last k))⁻¹)⁻¹ := by group
    _ = _ := by rw [h]; group

def Good {n l : ℕ} (H : Subgroup (P n)) (g : Fin l → P n) : Prop :=
  ∀ x y : Fin l → H, x ≠ y → word g x = word g y → ∃ i, 10*moved ((x i : P n)*(y i : P n)⁻¹) < n

def coll {n l : ℕ} {H : Subgroup (P n)} (x y : Fin l → H) : Finset (Fin l → P n) := by
  classical
  exact univ.filter (fun g ↦ x ≠ y ∧ word g x = word g y ∧ ∀ i, n ≤ 10*moved ((x i : P n)*(y i : P n)⁻¹))

lemma per_pair {n k : ℕ} {H : Subgroup (P n)} (x y : Fin (k+1) → H)
    (B : ℕ) (hB : ∀ d : P n, n ≤ 10*moved d → ∀ j : ℕ, moved d ≤ 3*j → B ≤ j.factorial) :
    (coll x y).card * B ≤ Fintype.card (Fin (k+1) → P n) := by
  classical
  rcases (coll x y).eq_empty_or_nonempty with hz|⟨g0,h0⟩
  · simp [hz]
  let d := (x (Fin.last k) : P n) * (y (Fin.last k) : P n)⁻¹
  obtain ⟨s,hs,hm⟩ := independent d
  have hc (g : ↥(coll x y)) := (Finset.mem_filter.mp g.property).2
  have hfac := hB d ((hc ⟨g0,h0⟩).2.2 (Fin.last k)) s.card hm
  let E := fun v : Perm ↥s ↦ (Perm.ofSubtype v : P n)
  let embed (z : ↥(coll x y) × Perm ↥s) : Fin (k+1) → P n :=
    Fin.snoc (Fin.init z.1.val) (z.1.val (Fin.last k) * E z.2)
  have hI : Function.Injective embed := by
    rintro ⟨g,v⟩ ⟨h,w⟩ eq
    have hinit := congrArg Fin.init eq
    change Fin.init (Fin.snoc _ _) = Fin.init (Fin.snoc _ _) at hinit
    rw [Fin.init_snoc,Fin.init_snoc] at hinit
    have hend := congrFun eq (Fin.last k)
    change Fin.snoc _ _ _ = Fin.snoc _ _ _ at hend
    rw [Fin.snoc_last,Fin.snoc_last] at hend
    have h0 : g.val (Fin.last k)*d*(g.val (Fin.last k))⁻¹ =
        h.val (Fin.last k)*d*(h.val (Fin.last k))⁻¹ := by
      rw [show g.val (Fin.last k)*d*(g.val (Fin.last k))⁻¹ = _ from last_equation (hc g).2.1,
        show h.val (Fin.last k)*d*(h.val (Fin.last k))⁻¹ = _ from last_equation (hc h).2.1,hinit]
    have hvw : v=w := by
      apply twisted_inj d s hs
      change (E v)⁻¹ * d * E v = (E w)⁻¹ * d * E w
      calc
        _ = (g.val (Fin.last k)*E v)⁻¹ * (g.val (Fin.last k)*d*(g.val (Fin.last k))⁻¹) *
            (g.val (Fin.last k)*E v) := by group
        _ = _ := by rw [hend,h0]; group
    subst w
    have hl := mul_right_cancel hend
    have he : g.val = h.val := by
      rw [← Fin.snoc_init_self g.val,← Fin.snoc_init_self h.val,hinit,hl]
    exact Prod.ext (Subtype.ext he) rfl
  have hcard := Fintype.card_le_of_injective embed hI
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm] at hcard
  exact (Nat.mul_le_mul_left _ hfac).trans hcard


lemma large_class {n : ℕ} (hn : 20000 ≤ n) (d : P n) (hd : n ≤ 10*moved d)
    (j : ℕ) (hj : moved d ≤ 3*j) : n^(n/100) ≤ j.factorial := by
  let t := n/100
  have ht : 200 ≤ t := by dsimp [t]; omega
  have hnt : n ≤ 100*t+99 := by dsimp [t]; omega
  have hsq : n ≤ t*t := by nlinarith [Nat.mul_le_mul_left t ht]
  have h3 : t+2*t ≤ j := by dsimp [t]; omega
  calc
    n^t ≤ (t*t)^t := Nat.pow_le_pow_left hsq t
    _ = t^(2*t) := by rw [pow_mul,pow_two]
    _ ≤ t.factorial*(t+1)^(2*t) := by
      simpa using Nat.mul_le_mul (show 1 ≤ t.factorial from Nat.factorial_pos t)
        (Nat.pow_le_pow_left t.le_succ (2*t))
    _ ≤ (t+2*t).factorial := Nat.factorial_mul_pow_le_factorial
    _ ≤ _ := Nat.factorial_le h3

lemma small_tuples {h n l L : ℕ} (hh : 1 ≤ h) (hn : 20000 ≤ n) (hl : l ≤ L)
    (hsmall : h^(400*L) ≤ n.factorial) : (h^l)^2 * n ≤ n^(n/100) := by
  let t := n/100
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hn' : n ≤ (t-1)*200 := by dsimp [t]; omega
  have hpow : ((h^l)^2)^200 ≤ (n^(t-1))^200 := calc
    _ = h^(400*l) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ h^(400*L) := Nat.pow_le_pow_right hh (by omega)
    _ ≤ n^n := hsmall.trans (Nat.factorial_le_pow n)
    _ ≤ n^((t-1)*200) := Nat.pow_le_pow_right (by omega) hn'
    _ = _ := pow_mul _ _ _
  have hle : (h^l)^2 ≤ n^(t-1) := by
    by_contra! hlt
    exact (not_lt_of_ge hpow) (Nat.pow_lt_pow_left hlt (by decide))
  calc
    _ ≤ n^(t-1)*n := Nat.mul_le_mul_right n hle
    _ = n^t := by rw [← pow_succ]; congr 1; omega

def bad {n l : ℕ} (H : Subgroup (P n)) : Finset (Fin l → P n) := by
  classical
  exact univ.filter (fun g ↦ ¬ Good H g)

lemma count_bad {n l : ℕ} (hn : 20000 ≤ n) (H : Subgroup (P n)) :
    (bad (l := l) H).card * n^(n/100) ≤ ((Nat.card H)^l)^2 * Fintype.card (Fin l → P n) := by
  classical
  cases l with
  | zero =>
    have hb : bad (l := 0) H = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro g hg
      exact (Finset.mem_filter.mp hg).2 (fun x y h ↦ (h (Subsingleton.elim x y)).elim)
    simp [hb]
  | succ k =>
    let pairs := (univ : Finset ((Fin (k+1) → H) × (Fin (k+1) → H)))
    let S := fun z : (Fin (k+1) → H) × (Fin (k+1) → H) ↦ coll z.1 z.2
    have hsub : bad (l := k+1) H ⊆ pairs.biUnion S := by
      intro g hg
      have hnot := (Finset.mem_filter.mp hg).2
      change ¬ ∀ x y : Fin (k+1) → H, x ≠ y → word g x = word g y →
        ∃ i, 10*moved ((x i : P n)*(y i : P n)⁻¹) < n at hnot
      push_neg at hnot
      obtain ⟨x,y,hxy,hword,hbig⟩ := hnot
      exact mem_biUnion.mpr ⟨(x,y),mem_univ _,mem_filter.mpr ⟨mem_univ _,hxy,hword,hbig⟩⟩
    have hsum := (card_le_card hsub).trans card_biUnion_le
    calc
      _ ≤ (∑ z ∈ pairs, (S z).card)*n^(n/100) := Nat.mul_le_mul_right _ hsum
      _ = ∑ z ∈ pairs, (S z).card*n^(n/100) := Finset.sum_mul _ _ _
      _ ≤ ∑ _z ∈ pairs, Fintype.card (Fin (k+1) → P n) :=
        Finset.sum_le_sum (fun z _ ↦ per_pair _ _ _ (large_class hn))
      _ = _ := by
        dsimp [pairs]
        simp [Nat.card_eq_fintype_card,pow_two]

end RandomFactors
open RandomFactors
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_63626.main := by
  classical
  intro H hH l hl
  obtain ⟨L,hL⟩ := hl
  let good (n : ℕ) := Nat.card {g : Fin (l n) → P n // Good (H n) g}
  let total (n : ℕ) := Fintype.card (Fin (l n) → P n)
  change Tendsto (fun n ↦ (good n : ℝ) / (Nat.card (Fin (l n) → P n) : ℝ)) atTop (𝓝 1)
  simp only [Nat.card_eq_fintype_card]
  change Tendsto (fun n ↦ (good n : ℝ)/(total n : ℝ)) atTop (𝓝 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ ↦ 1 - 1/(n:ℝ))
    (h := fun _ : ℕ ↦ (1:ℝ))
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  · exact tendsto_const_nhds
  · filter_upwards [hH (400*L),hL,eventually_ge_atTop 20000] with n hs hl hn
    let D := (bad (l := l n) (H n)).card
    have hc := count_bad (l := l n) hn (H n)
    have hsmall := small_tuples (h := Nat.card (H n)) (Nat.card_pos) hn hl hs
    have htot : D*n ≤ total n := by
      have hpow : 0 < n^(n/100) := by positivity
      apply Nat.le_of_mul_le_mul_right (c := n^(n/100)) _ hpow
      calc
        _ = (D*n^(n/100))*n := by ring
        _ ≤ (((Nat.card (H n))^(l n))^2 *total n)*n := Nat.mul_le_mul_right n hc
        _ = (((Nat.card (H n))^(l n))^2 *n)*total n := by ring
        _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right (total n) hsmall
    have hcard : good n + D = total n := by
      simp only [good, D, bad, total,Nat.card_eq_fintype_card,Fintype.card_subtype]
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (l n) → P n))) (Good (H n))
    have ht : 0 < (total n : ℝ) := by exact_mod_cast Fintype.card_pos
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hh : (D : ℝ)*n ≤ total n := by exact_mod_cast htot
    have he : (good n : ℝ) + D = total n := by exact_mod_cast hcard
    rw [le_div_iff₀ ht]
    field_simp
    nlinarith [congrArg (fun x : ℝ ↦ x*n) he]
  · apply Filter.Eventually.of_forall
    intro n
    have hc : good n ≤ total n := by
      simpa [good,total,Nat.card_eq_fintype_card] using Fintype.card_subtype_le (Good (H n))
    exact (div_le_one (by exact_mod_cast (Fintype.card_pos : 0 < total n))).mpr (by exact_mod_cast hc)

end
