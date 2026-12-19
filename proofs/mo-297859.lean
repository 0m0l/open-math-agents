import OMAStatements.S_mo_297859

namespace OMA.S_mo_297859
open Finset

private lemma sum_multiplicity {n b : ℕ} (G : Groups b n) :
    (∑ a, multiplicity G a) = ∑ j, (G j).card := by
  simp only [multiplicity,Finset.sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin b)))]
  apply sum_congr rfl
  intro j _
  rw [← Finset.sum_filter]
  simp

private lemma multiplicity_le {n b : ℕ} (G : Groups b n) (a : Fin n) : multiplicity G a≤b := by
  unfold multiplicity
  calc
    _ ≤ ∑ _ : Fin b, 1 := sum_le_sum fun j _ => by split <;> omega
    _ = _ := by simp

private def energy {b n : ℕ} (G : Groups b n) : ℕ := ∑ j, (G j).card^2

private lemma balance {n b : ℕ} (c : Counts n) (hc : ∀ a, c a≤b) :
    ∃ G : Groups b n, multiplicity G=c ∧ ∀ i j, (G i).card≤(G j).card+1 := by
  classical
  let R : Groups b n := fun j => univ.filter (fun a => j.val<c a)
  have hR : multiplicity R=c := by
    funext a
    have hsel : (range b).filter (fun j => j<c a) = range (c a) := by
      ext j; have := hc a; simp; omega
    change (∑ j : Fin b, if a∈univ.filter (fun a => j.val<c a) then 1 else 0) = c a
    simp only [mem_filter,mem_univ,true_and]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j<c a then 1 else 0),← Finset.sum_filter,hsel]
    simp
  let F := univ.filter (fun G : Groups b n => multiplicity G=c)
  obtain ⟨G,hG,hmin⟩ := exists_min_image F energy ⟨R,mem_filter.mpr ⟨mem_univ _,hR⟩⟩
  refine ⟨G,(mem_filter.mp hG).2,?_⟩
  intro i j
  by_contra! h
  have hij : i ≠ j := by rintro rfl; omega
  have hn : ¬ G i ⊆ G j := fun hh => by have := card_le_card hh; omega
  obtain ⟨a,hai,haj⟩ := not_subset.mp hn
  let T : Groups b n := fun l => if l=i then (G i).erase a else if l=j then insert a (G j) else G l
  have replace (f : Finset (Fin n) → ℤ) :
      (∑ l, f (T l)) = (∑ l, f (G l))+(f ((G i).erase a)-f (G i))+(f (insert a (G j))-f (G j)) := by
    calc
      _ = ∑ l, (f (G l)+(if l=i then f ((G i).erase a)-f (G i) else 0)
          +(if l=j then f (insert a (G j))-f (G j) else 0)) := by
        apply sum_congr rfl
        intro l _
        by_cases hi : l=i <;> by_cases hj : l=j <;> simp_all [T]
      _ = _ := by simp [sum_add_distrib]
  have ht : multiplicity T=c := by
    rw [← (mem_filter.mp hG).2]
    funext x
    have hh := replace (fun S => if x∈S then 1 else 0)
    change (∑ l, if x∈T l then 1 else 0) = ∑ l, if x∈G l then 1 else 0
    by_cases hx : x=a
    · subst x
      simp only [notMem_erase,reduceIte,hai,haj,mem_insert_self,Int.reduceNeg,sub_zero,zero_sub] at hh
      ring_nf at hh
      exact_mod_cast hh
    · have h1 : (x∈(G i).erase a) ↔ x∈G i := by simp [hx]
      have h2 : (x∈insert a (G j)) ↔ x∈G j := by simp [hx]
      simp only [h1,h2,sub_self,add_zero] at hh
      exact_mod_cast hh
  have hT := hmin T (mem_filter.mpr ⟨mem_univ _,ht⟩)
  have he := replace (fun S => (S.card:ℤ)^2)
  have hp : 0<(G i).card := card_pos.mpr ⟨a,hai⟩
  rw [card_erase_of_mem hai,card_insert_of_notMem haj,Nat.cast_sub (by omega : 1≤(G i).card)] at he
  have hl : energy T < energy G := by
    unfold energy
    zify at h ⊢
    push_cast at he
    nlinarith
  omega

private lemma cap_of_balance {n b k : ℕ} (G : Groups b n)
    (h : ∀ i j, (G i).card ≤ (G j).card+1) (hs : (∑ j, (G j).card) ≤ b*k) :
    ∀ j, (G j).card ≤ k := by
  intro i
  by_contra! hi
  have hl (j) : k ≤ (G j).card := by have := h i j; omega
  have hh := sum_lt_sum (s := univ) (f := fun _ : Fin b => k)
    (g := fun j => (G j).card) (fun j _ => hl j) ⟨i,mem_univ _,hi⟩
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
  omega

private lemma fits_iff {n b k : ℕ} (c : Counts n) :
    fits c b k ↔ (∑ a,c a) ≤ b*k ∧ ∀ a, c a ≤ b := by
  constructor
  · rintro ⟨G,rfl,h⟩
    rw [sum_multiplicity]
    exact ⟨by simpa using sum_le_sum (s := univ) (fun j _ => h j),multiplicity_le G⟩
  · rintro ⟨hs,hc⟩
    obtain ⟨G,hG,he⟩ := balance c hc
    refine ⟨G,hG,cap_of_balance G he ?_⟩
    rwa [← sum_multiplicity,hG]

private lemma minimum_formula {n k : ℕ} (c : Counts n) (hk : 0 < k) :
    minimumGroups c k = smallFormula c k := by
  have h (b : ℕ) : fits c b k ↔ smallFormula c k ≤ b := by
    rw [fits_iff,smallFormula,max_le_iff,Finset.sup_le_iff]
    simp only [mem_univ,forall_const]
    apply and_congr_left'
    rw [← Nat.lt_succ_iff (n := b),Nat.div_lt_iff_lt_mul hk,Nat.succ_mul]
    omega
  have : {b | fits c b k} = Set.Ici (smallFormula c k) := Set.ext fun b => h b
  exact (congrArg sInf this).trans csInf_Ici

private lemma choose_counts {n : ℕ} (c : Counts n) (r : ℕ) (h : r ≤ ∑ i,c i) :
    ∃ d : Counts n, (∀ i, d i ≤ c i) ∧ (∑ i,d i) = r := by
  induction n generalizing r with
  | zero =>
    refine ⟨c,fun _ => le_rfl,?_⟩
    simpa using (h.antisymm (Nat.zero_le _)).symm
  | succ n ih =>
    let a := min r (c 0)
    obtain ⟨d,hd,hs⟩ := ih (fun i : Fin n => c i.succ) (r-a) (by
      rw [Fin.sum_univ_succ] at h
      dsimp [a]; omega)
    refine ⟨Fin.cons a d,?_,?_⟩
    · intro i
      refine Fin.cases (by simp [a]) (fun j => ?_) i
      exact hd j
    · rw [Fin.sum_univ_succ]
      simp [a,hs]

private lemma full_iff {n t k : ℕ} (c : Counts n) :
    full c t k ↔ t*k ≤ ∑ a,min (c a) t := by
  constructor
  · rintro ⟨G,hc,hg⟩
    have hl := sum_le_sum (s := univ) (fun i _ => le_min (hc i) (multiplicity_le G i))
    simpa [sum_multiplicity,hg] using hl
  · intro h
    obtain ⟨d,hd,hs⟩ := choose_counts (fun a => min (c a) t) (t*k) h
    obtain ⟨G,hG,he⟩ := balance d (fun a => (hd a).trans (min_le_right _ _))
    have hsum : (∑ i,(G i).card) = t*k := by rw [← sum_multiplicity,hG,hs]
    have hcap := cap_of_balance G he hsum.le
    refine ⟨G,fun a => by rw [hG]; exact (hd a).trans (min_le_left _ _),?_⟩
    intro i
    refine (hcap i).antisymm ?_
    by_contra! hi
    have hh := sum_lt_sum (s := univ) (f := fun j => (G j).card)
      (g := fun _ : Fin t => k) (fun j _ => hcap j) ⟨i,mem_univ _,hi⟩
    simp [hsum] at hh

private lemma complete_iff {n t k : ℕ} (c : Counts n) (hk : 0 < k) :
    completeFull c t k ↔ t*k ≤ ∑ a,min (c a) t := by
  rw [← full_iff]
  constructor
  · rintro ⟨b,G,hG,_,hfull⟩
    refine ⟨fun j => G (j.castAdd b),?_,hfull⟩
    intro a
    rw [← hG]
    simp only [multiplicity,Fin.sum_univ_add]
    exact Nat.le_add_right _ _
  · rintro ⟨G,hc,hg⟩
    let d (a : Fin n) := c a - multiplicity G a
    let b := ∑ a,d a
    obtain ⟨H,hH,hcap⟩ := (fits_iff (b := b) (k := 1) d).2
      ⟨by simp [b], fun a => single_le_sum (fun j _ => Nat.zero_le (d j)) (mem_univ a)⟩
    refine ⟨b,Fin.addCases G H,?_,?_,?_⟩
    · funext a
      simp only [multiplicity,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right]
      change multiplicity G a + multiplicity H a = c a
      rw [hH]
      exact Nat.add_sub_of_le (hc a)
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using (hg j).le
      · simpa using (hcap j).trans hk
    · intro j
      simpa using hg j

private lemma maximum_formula {n k : ℕ} (c : Counts n) (hk : 0 < k) :
    maximumFull c k = fullFormula c k := by
  let S := {t | completeFull c t k}
  have hb {t : ℕ} (ht : t∈S) : t ≤ ∑ a,c a := by
    have h := (complete_iff c hk).1 ht
    exact (Nat.le_mul_of_pos_right t hk).trans
      (h.trans (sum_le_sum fun _ _ => min_le_left _ _))
  have hz : 0∈S := (complete_iff c hk).2 (by simp)
  change sSup S = _
  apply le_antisymm
  · apply csSup_le ⟨0,hz⟩
    intro t ht
    have hi := (complete_iff c hk).1 ht
    have hh := Finset.le_sup (f := fun j => if j*k ≤ ∑ a,min (c a) j then j else 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hb ht)))
    simpa [fullFormula,hi] using hh
  · apply Finset.sup_le
    intro t _
    split_ifs with ht
    · exact le_csSup ⟨_,fun _ h => hb h⟩ ((complete_iff c hk).2 ht)
    · exact Nat.zero_le _

private def histogram {m n : ℕ} (w : Fin m → Fin n) (a : Fin n) : Fin (m+1) :=
  ⟨occupied w a,Nat.lt_succ_of_le (by
    unfold occupied
    calc
      _ ≤ ∑ _ : Fin m, 1 := sum_le_sum fun j _ => by split <;> omega
      _ = _ := by simp)⟩

private lemma fiber_card {m n : ℕ} (c : Fin n → Fin (m+1)) :
    (univ.filter (fun w : Fin m → Fin n => histogram w=c)).card =
    if (∑ a,(c a).val)=m then Nat.multinomial univ (fun a => (c a).val) else 0 := by
  classical
  let D : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun a => (c a).val)
  let W (w : Fin m → Fin n) : Fin n →₀ ℕ := ∑ j,Finsupp.single (w j) 1
  have hw (w : Fin m → Fin n) : W w=D ↔ histogram w=c := by
    have hh (a) : W w a = occupied w a := by
      simp only [W,Finsupp.finsetSum_apply,Finsupp.single_apply,occupied]
    constructor
    · intro h
      funext a
      apply Fin.ext
      exact (hh a).symm.trans (DFunLike.congr_fun h a)
    · intro h
      ext a
      rw [hh]
      exact congrArg Fin.val (congrFun h a)
  have he : ((∑ a : Fin n, MvPolynomial.X a : MvPolynomial (Fin n) ℕ)^m) =
      ∑ w : Fin m → Fin n, MvPolynomial.monomial (W w) 1 := by
    calc
      _ = ∏ _ : Fin m, (∑ a : Fin n, MvPolynomial.X a : MvPolynomial (Fin n) ℕ) := by simp
      _ = ∑ w : Fin m → Fin n, ∏ j,MvPolynomial.X (w j) := Fintype.prod_sum _
      _ = _ := sum_congr rfl fun w _ => (MvPolynomial.monomial_sum_one univ
        (fun j => Finsupp.single (w j) 1)).symm
  have h := congrArg (MvPolynomial.coeff D) he
  rw [MvPolynomial.coeff_sum_X_pow_of_fintype,MvPolynomial.coeff_sum] at h
  simp only [MvPolynomial.coeff_monomial,hw] at h
  rw [← Finsupp.multinomial_of_support_subset (Finset.subset_univ D.support),
    Finsupp.sum_of_support_subset D (Finset.subset_univ D.support) _ (by simp)] at h
  simpa [D] using h.symm

private lemma occupancy_sum (m n : ℕ) (f : Counts n → ℕ) :
    expectation m n f = occupancyAverage m n f := by
  classical
  unfold expectation occupancyAverage
  congr 1
  calc
    _ = ∑ c : Fin n → Fin (m+1), ∑ w ∈ univ.filter
      (fun w : Fin m → Fin n => histogram w=c), (f (occupied w):ℚ) := by
      symm
      exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    _ = _ := by
      apply sum_congr rfl
      intro c _
      have hh : (∑ w ∈ univ.filter (fun w : Fin m → Fin n => histogram w=c), (f (occupied w):ℚ)) =
          (univ.filter (fun w : Fin m → Fin n => histogram w=c)).card * (f (fun a => (c a).val):ℚ) := by
        have hm : ∀ w ∈ univ.filter (fun w : Fin m → Fin n => histogram w=c),
            (f (occupied w):ℚ) = (f (fun a => (c a).val):ℚ) := by
          intro w hw
          have h := (mem_filter.mp hw).2
          congr 2
          funext a
          exact congrArg Fin.val (congrFun h a)
        simpa using sum_congr rfl hm
      rw [hh,fiber_card]
      split_ifs <;> simp

end OMA.S_mo_297859
open OMA.S_mo_297859 in
theorem OMA.solution : type_of% @OMA.S_mo_297859.main := by
  refine ⟨fun c => fits_iff c,fun c hk => complete_iff c hk,
    fun c hk => ⟨minimum_formula c hk,maximum_formula c hk⟩,?_⟩
  intro m n k _ hk
  exact ⟨by simpa only [minimum_formula _ hk] using occupancy_sum m n (fun c => minimumGroups c k),
    by simpa only [maximum_formula _ hk] using occupancy_sum m n (fun c => maximumFull c k)⟩
