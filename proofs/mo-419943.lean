import OMAStatements.S_mo_419943

/-! Finite uniform coupling and prime-gap bounds. Credit: @seionwon. -/

namespace PrimeMin
open Finset OMA.S_mo_419943

private def unitWeight (A B : Finset ℕ) : ℚ := 1/((A.card : ℚ)*B.card)

private def tilted (k : ℚ) (a b : ℕ → ℚ) (i j : ℕ) : ℚ := k*(1+a i*b j)

private def pulse (r s i : ℕ) : ℚ := (if i=r then 1 else 0) - (if i=s then 1 else 0)

private theorem line (T : Finset ℕ) (k a : ℚ) (b : ℕ → ℚ) :
    (∑ j ∈ T, k*(1+a*b j))= k*((T.card : ℚ)+a*∑ j ∈ T, b j) := by
  rw [←mul_sum,sum_add_distrib,←mul_sum]
  simp

private theorem rectangle (S T : Finset ℕ) (k : ℚ) (a b : ℕ → ℚ) :
    (∑ i ∈ S, ∑ j ∈ T, tilted k a b i j) =
    k*((S.card : ℚ)*T.card + (∑ i ∈ S, a i)*(∑ j ∈ T, b j)) := by
  simp only [tilted,line]
  rw [←mul_sum,sum_add_distrib,←sum_mul]
  simp

private theorem pulses (T : Finset ℕ) (r s : ℕ) :
    (∑ j ∈ T, pulse r s j) = (if r∈T then 1 else 0) - (if s∈T then 1 else 0) := by
  simp [pulse,sum_sub_distrib]

private theorem base_positive {A B : Finset ℕ} (ha : A.Nonempty) (hb : B.Nonempty) :
    0<unitWeight A B := by
  have a : (0:ℚ)<A.card := by exact_mod_cast card_pos.mpr ha
  have b : (0:ℚ)<B.card := by exact_mod_cast card_pos.mpr hb
  exact one_div_pos.mpr (mul_pos a b)

private theorem is_table {A B : Finset ℕ} (ha : A.Nonempty) (hb : B.Nonempty)
    (a b : ℕ → ℚ) (asum : ∑ i ∈ A, a i=0) (bsum : ∑ j ∈ B, b j=0)
    (positive : ∀ i ∈ A, ∀ j ∈ B, 0≤1+a i*b j) :
    tables A B (tilted (unitWeight A B) a b) := by
  have ca : (A.card : ℚ)≠0 := by exact_mod_cast (card_pos.mpr ha).ne'
  have cb : (B.card : ℚ)≠0 := by exact_mod_cast (card_pos.mpr hb).ne'
  refine ⟨fun i hi j hj => mul_nonneg (base_positive ha hb).le (positive i hi j hj),?_,?_⟩
  · intro i _
    simp only [tilted,line,bsum,mul_zero,add_zero,unitWeight]
    field_simp
  · intro j _
    simp_rw [tilted,mul_comm (a _) (b j)]
    rw [line,asum]
    simp only [mul_zero,add_zero,unitWeight]
    field_simp

private theorem scale_tails (A B : Finset ℕ) (x y : ℕ) :
    unitWeight A B * (((above A x).card : ℚ)*(above B y).card)=tail A x*tail B y := by
  simp [unitWeight,tail,div_eq_mul_inv]
  ring

private theorem flat {A B : Finset ℕ} (ha : A.Nonempty) (hb : B.Nonempty) (m : ℕ) :
    ∃ w, tables A B w ∧ factors A B m w := by
  let zero : ℕ → ℚ := fun _ => 0
  refine ⟨tilted (unitWeight A B) zero zero,is_table ha hb zero zero (by simp [zero])
    (by simp [zero]) (by simp [zero]),?_⟩
  intro x y
  rw [joint,rectangle]
  simpa [zero,mul_pow] using congrArg (fun v : ℚ => v^m) (scale_tails A B x y)

private theorem dependent {A B : Finset ℕ} (ha : 2≤A.card) (hb : 2≤B.card) (m : ℕ) :
    ∃ w, tables A B w ∧ ¬factors A B (m+1) w := by
  have na : A.Nonempty := card_pos.mp (by omega)
  have nb : B.Nonempty := card_pos.mp (by omega)
  let r := A.min' na
  let t := B.min' nb
  have hr : r∈A := min'_mem _ _
  have ht : t∈B := min'_mem _ _
  obtain ⟨s,hs,hsr⟩ := exists_mem_ne ha r
  obtain ⟨v,hv,hvt⟩ := exists_mem_ne hb t
  have hrs : r<s := lt_of_le_of_ne (min'_le _ s hs) hsr.symm
  have htv : t<v := lt_of_le_of_ne (min'_le _ v hv) hvt.symm
  let k := unitWeight A B
  let w := tilted k (pulse r s) (pulse t v)
  refine ⟨w,is_table na nb _ _ (by simp [pulses,hr,hs]) (by simp [pulses,ht,hv]) ?_,?_⟩
  · intro i _ j _
    unfold pulse
    split_ifs <;> norm_num
  · intro ind
    have h := ind r t
    have scalar : joint A B w r t = tail A r*tail B t+k := by
      rw [joint,show w=tilted k (pulse r s) (pulse t v) from rfl,rectangle,pulses,pulses]
      simp only [above,mem_filter,lt_irrefl,and_false,if_false,hs,hrs,hv,htv,and_self,
        if_true,zero_sub,neg_mul_neg,one_mul]
      rw [mul_add,mul_one]
      exact congrArg (fun z : ℚ => z+k) (scale_tails A B r t)
    rw [scalar,←mul_pow] at h
    have nonneg : 0≤tail A r*tail B t := by unfold tail; positivity
    have less : tail A r*tail B t < tail A r*tail B t+k := lt_add_of_pos_right _ (base_positive na nb)
    exact (pow_lt_pow_left₀ less nonneg (by omega : m+1≠0)).ne h.symm

private theorem forced {A B : Finset ℕ} (ha : A.Nonempty) (hb : B.Nonempty)
    {w : ℕ → ℕ → ℚ} (law : tables A B w) (small : A.card=1 ∨ B.card=1) (m : ℕ) :
    factors A B m w := by
  have const : ∀ i∈A, ∀ j∈B, w i j=unitWeight A B := by
    rcases small with h|h
    · obtain ⟨a,eq⟩ := card_eq_one.mp h
      subst A
      intro i hi j hj
      obtain rfl : i=a := mem_singleton.mp hi
      simpa [unitWeight] using law.2.2 j hj
    · obtain ⟨b,eq⟩ := card_eq_one.mp h
      subst B
      intro i hi j hj
      obtain rfl : j=b := mem_singleton.mp hj
      simpa [unitWeight] using law.2.1 i hi
  intro x y
  have v : joint A B w x y = tail A x*tail B y := by
    unfold joint
    calc
      _ = ∑ i ∈ above A x, ∑ _j ∈ above B y, unitWeight A B := by
        refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
        exact const i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      _ = unitWeight A B * (((above A x).card : ℚ)*(above B y).card) := by simp; ring
      _ = _ := scale_tails _ _ _ _
  rw [v,mul_pow]

theorem couplings {A B : Finset ℕ} (ha : A.Nonempty) (hb : B.Nonempty) (m : ℕ) :
    (∃ w, tables A B w ∧ factors A B (m+1) w) ∧
    ((∃ w, tables A B w ∧ ¬factors A B (m+1) w) ↔ 2≤A.card ∧ 2≤B.card) := by
  refine ⟨flat ha hb _,⟨?_,fun h => dependent h.1 h.2 m⟩⟩
  rintro ⟨w,hw,hn⟩
  by_contra h
  have ap := card_pos.mpr ha
  have bp := card_pos.mpr hb
  exact hn (forced ha hb hw (by omega) _)

end PrimeMin

namespace PrimeMin
open Finset OMA.S_mo_419943

private theorem tailTuples (A : Finset ℕ) (m t : ℕ) :
    (draws A m).filter (fun f => t<low f)=draws (above A t) m := by
  classical
  ext f
  simp [draws,low,above,Fintype.mem_piFinset,Finset.lt_inf'_iff,forall_and]

private theorem layer (N a : ℕ) (h : a ≤ N) :
    (∑ t ∈ range N, if t<a then (1:ℚ) else 0) = a := by
  rw [sum_boole]
  have eq : (range N).filter (fun t => t<a)=range a := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp [eq]

/-- Distribution-function expression, with the mean defined by the original full sample space. -/
theorem mean_eq_tails (N m : ℕ) : mean N m = ∑ t ∈ range N, (tail (support N) t)^(m+1) := by
  classical
  let A := support N
  have lk (f : Fin (m+1) → ℕ) (hf : f∈draws A m) : low f ≤ N := by
    have mem := Fintype.mem_piFinset.mp hf 0
    have hf0 := mem_range.mp (mem_filter.mp mem).1
    have le := (Finset.univ : Finset (Fin (m+1))).inf'_le (f:=f) (mem_univ 0)
    change low f ≤ f 0 at le
    omega
  have total : (∑ f ∈ draws A m, (low f : ℚ)) =
      ∑ t ∈ range N, (((above A t).card : ℚ)^(m+1)) := by
    calc
      _ = ∑ f ∈ draws A m, ∑ t ∈ range N, if t<low f then (1:ℚ) else 0 :=
        sum_congr rfl (fun f hf => (layer N _ (lk f hf)).symm)
      _ = ∑ t ∈ range N, ∑ f ∈ draws A m, if t<low f then (1:ℚ) else 0 := sum_comm
      _ = _ := by
        refine sum_congr rfl (fun t _ => ?_)
        rw [sum_boole,tailTuples,draws,Fintype.card_piFinset_const,Nat.cast_pow]
  change (∑ f ∈ draws A m, (low f : ℚ)) / (A.card : ℚ)^(m+1) = _
  rw [total,Finset.sum_div]
  simp [tail,A,div_pow]

theorem mean_bounds {N r : ℕ} (hr : r∈support N) (least : ∀ x∈support N, r≤x) (m : ℕ) :
    (r : ℚ) ≤ mean N m ∧ mean N m ≤ (r : ℚ)+tolerance N m := by
  classical
  let A := support N
  have rn : r≤N := by have h := mem_range.mp (mem_filter.mp hr).1; omega
  have card : 0<A.card := card_pos.mpr ⟨r,hr⟩
  have realCard : 0<(A.card : ℚ) := by exact_mod_cast card
  let q : ℚ := ((A.card-1 : ℕ) : ℚ)/A.card
  have qpos : 0≤q := by dsimp [q]; positivity
  have before (t : ℕ) (lt : t<r) : tail A t=1 := by
    have eq : above A t=A := filter_true_of_mem (fun x hx => lt_of_lt_of_le lt (least x hx))
    simp [tail,eq,realCard.ne']
  have after (t : ℕ) (le : r≤t) : tail A t≤q := by
    have sub : above A t ⊆ A.erase r := by
      intro x hx
      obtain ⟨ha,hx⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨by omega,ha⟩
    have size := card_le_card sub
    rw [card_erase_of_mem hr] at size
    apply div_le_div_of_nonneg_right _ realCard.le
    exact_mod_cast size
  rw [mean_eq_tails]
  change (r : ℚ)≤ ∑ t ∈ range N, (tail A t)^(m+1) ∧ _
  have split := sum_range_add_sum_Ico (fun t => (tail A t)^(m+1)) rn
  have first : ∑ t ∈ range r, (tail A t)^(m+1) = (r : ℚ) := by
    calc
      _ = ∑ _t ∈ range r, (1:ℚ) := sum_congr rfl (fun t ht => by rw [before t (mem_range.mp ht),one_pow])
      _ = _ := by simp
  have lo : 0≤ ∑ t ∈ Ico r N, (tail A t)^(m+1) := by
    exact sum_nonneg (fun t _ => by unfold tail; positivity)
  have hi : ∑ t ∈ Ico r N, (tail A t)^(m+1) ≤ (N : ℚ)*q^(m+1) := by
    calc
      _ ≤ ∑ _t ∈ Ico r N, q^(m+1) := sum_le_sum (fun t ht =>
        pow_le_pow_left₀ (by unfold tail; positivity) (after t (mem_Ico.mp ht).1) _)
      _ = ((N-r : ℕ) : ℚ)*q^(m+1) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le N r)) (pow_nonneg qpos _)
  rw [first] at split
  change _ ∧ (∑ t ∈ range N, (tail A t)^(m+1)) ≤ (r : ℚ)+(N : ℚ)*q^(m+1)
  constructor <;> linarith

end PrimeMin

namespace PrimeMin
open Finset OMA.S_mo_419943

theorem support_nonempty {N : ℕ} (h : 3≤N) : (support N).Nonempty := by
  use N-1
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),by omega,?_⟩
  exact (Nat.coprime_self_sub_left (show 1≤N by omega)).mpr (Nat.coprime_one_left _)

private theorem next_spec (p : ℕ) : p<OMA.S_mo_419943.next p ∧ (OMA.S_mo_419943.next p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p+1))

private theorem next_le {p t : ℕ} (h : p<t) (prime : t.Prime) : OMA.S_mo_419943.next p ≤ t :=
  Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨h,prime⟩

/-- The first member of the primorial support is the next prime, in the finite range asked for. -/
theorem next_least {p : ℕ} (hp : 3≤p) :
    OMA.S_mo_419943.next p ∈ support (primorial p) ∧
    ∀ x ∈ support (primorial p), OMA.S_mo_419943.next p ≤ x := by
  let N := primorial p
  have hN : 3≤N := le_trans hp (le_primorial_self (n:=p))
  have h0 := support_nonempty hN
  let r := (support N).min' h0
  have hr : r∈support N := min'_mem _ _
  have part := mem_filter.mp hr
  have rpos : 1<r := part.2.1
  have rmax : r≤N := by have h := mem_range.mp part.1; omega
  have least (s : ℕ) (hs : s∈support N) : r ≤ s := min'_le _ s hs
  have prime : r.Prime := by
    have pf := Nat.minFac_prime (show r≠1 by omega)
    have le := Nat.minFac_le (show 0<r by omega)
    have a : r.minFac∈support N := by
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),pf.one_lt,
        part.2.2.coprime_dvd_left (Nat.minFac_dvd r)⟩
    have eq := le_antisymm le (least _ a)
    rwa [eq] at pf
  have gt : p<r := by
    have no := prime.coprime_iff_not_dvd.mp part.2.2
    by_contra! le
    exact no (prime.dvd_primorial_iff.mpr le)
  have nr := next_le gt prime
  have spec := next_spec p
  have mem : OMA.S_mo_419943.next p∈support N := mem_filter.mpr
    ⟨mem_range.mpr (by omega),spec.2.one_lt,
      spec.2.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_gt spec.1) (spec.2.dvd_primorial_iff.mp h))⟩
  exact ⟨mem,fun x hx => nr.trans (least x hx)⟩

end PrimeMin

open OMA.S_mo_419943 in
theorem OMA.solution : type_of% @OMA.S_mo_419943.main := by
  constructor
  · intro p q _ _ hp hq _ m
    exact PrimeMin.couplings (PrimeMin.support_nonempty (le_trans hp (le_primorial_self (n:=p))))
      (PrimeMin.support_nonempty (le_trans hq (le_primorial_self (n:=q)))) m
  · intro p _ hp m
    let q := OMA.S_mo_419943.next p
    let r := OMA.S_mo_419943.next q
    have hq : 3 ≤ q := by
      have lt : p<q := (Nat.find_spec (Nat.exists_infinite_primes (p+1))).1
      omega
    have h1 := PrimeMin.next_least hp
    have h2 := PrimeMin.next_least hq
    have lo := PrimeMin.mean_bounds h1.1 h1.2 m
    have hi := PrimeMin.mean_bounds h2.1 h2.2 m
    change mean (primorial q) m - mean (primorial p) m - tolerance (primorial q) m ≤ (r : ℚ)-q ∧
      (r : ℚ)-q ≤ mean (primorial q) m - mean (primorial p) m + tolerance (primorial p) m
    change (q : ℚ) ≤ _ ∧ _ ≤ (q : ℚ)+_ at lo
    change (r : ℚ) ≤ _ ∧ _ ≤ (r : ℚ)+_ at hi
    constructor <;> linarith [lo.1,lo.2,hi.1,hi.2]
