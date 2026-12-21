import OMAReductions.R_oeis_a262669_R1

-- Reduction oeis-a262669.R1.H2.R1 of step oeis-a262669.R1.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a262669_R1_H2_R1

open Finset

lemma grid_cover (n : ℕ) :
    n^2 ≤ 2 * (∑ i ∈ Icc 1 n, Nat.totient i) +
      (n/2)^2 + (n/3)^2 + ∑ i ∈ range n, (n/(2*i+5))^2 := by
  let I := Icc 1 n
  let R := fun a : ℕ => (Icc 1 a).filter a.Coprime
  let U := I.biUnion (fun a => {a} ×ˢ R a)
  let V := I.biUnion (fun a => R a ×ˢ {a})
  let D := fun p : ℕ => (Ioc 0 n).filter fun i => p ∣ i
  let W := fun p : ℕ => D p ×ˢ D p
  let L := (range n).biUnion fun i => W (2*i+5)
  have cover : I ×ˢ I ⊆ U ∪ V ∪ W 2 ∪ W 3 ∪ L := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have ia := mem_Icc.mp ha
    have ib := mem_Icc.mp hb
    simp only [mem_union]
    by_cases cop : a.Coprime b
    · left;left;left
      rcases le_total b a with le|le
      · left; exact mem_biUnion.mpr ⟨a,ha,mem_product.mpr ⟨mem_singleton_self _,
          mem_filter.mpr ⟨mem_Icc.mpr ⟨ib.1,le⟩,cop⟩⟩⟩
      · right; exact mem_biUnion.mpr ⟨b,hb,mem_product.mpr ⟨mem_filter.mpr
          ⟨mem_Icc.mpr ⟨ia.1,le⟩,cop.symm⟩,mem_singleton_self _⟩⟩
    obtain ⟨p,hp,da,db⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
    have hw : (a,b) ∈ W p := mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ia,da⟩,mem_filter.mpr ⟨mem_Ioc.mpr ib,db⟩⟩
    rcases hp.eq_two_or_odd with rfl|odd
    · exact .inl (.inl (.inr hw))
    by_cases three : p = 3
    · subst p; exact .inl (.inr hw)
    have := hp.two_le
    have pn := Nat.le_of_dvd ia.1 da
    right
    exact mem_biUnion.mpr ⟨(p-5)/2,mem_range.mpr (by omega),by
      rw [show 2*((p-5)/2)+5=p by omega];exact hw⟩
  have row (a : ℕ) : (R a).card = a.totient := by
    have he : Icc 1 a = Ico 1 (1+a) := by ext i;simp;omega
    unfold R
    rw [he,Nat.filter_coprime_Ico_eq_totient]
  have w (p : ℕ) : (W p).card = (n/p)^2 := by
    simp only [W,D,card_product,Nat.Ioc_filter_dvd_card_eq_div,sq]
  have u : U.card ≤ ∑ i ∈ I, Nat.totient i :=
    card_biUnion_le.trans (le_of_eq (sum_congr rfl (by intros;simp [row])))
  have v : V.card ≤ ∑ i ∈ I, Nat.totient i :=
    card_biUnion_le.trans (le_of_eq (sum_congr rfl (by intros;simp [row])))
  have l : L.card ≤ ∑ i ∈ range n, (n/(2*i+5))^2 :=
    card_biUnion_le.trans (le_of_eq (sum_congr rfl (fun i _ => w _)))
  have h := (card_le_card cover).trans (card_union_le _ _)
  have h2 := card_union_le (U ∪ V ∪ W 2) (W 3)
  have h3 := card_union_le (U ∪ V) (W 2)
  have h4 := card_union_le U V
  have ci : I.card=n := by simp [I]
  rw [card_product,ci,←sq] at h
  change n^2 ≤ 2 * (∑ i ∈ I, Nat.totient i) + _ + _ + _
  linarith only [h,h2,h3,h4,u,v,l,w 2,w 3]

lemma odd_tail (n : ℕ) :
    8 * (∑ i ∈ range n, (n/(2*i+5))^2) ≤ n^2 := by
  let f := fun i : ℕ => (n:ℚ)^2 / (4*(i+2:ℚ))
  have bound (i : ℕ) : ((n/(2*i+5) : ℕ):ℚ)^2 ≤ f i - f (i+1) := by
    have d : (((n/(2*i+5):ℕ):ℚ) * (2*i+5))^2 ≤ (n:ℚ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.div_mul_le_self n (2*i+5)) 2
    rw [mul_pow] at d
    unfold f
    push_cast
    field_simp
    nlinarith only [d,sq_nonneg (((n/(2*i+5):ℕ):ℚ))]
  have le := sum_le_sum (s := range n) (fun i _ => bound i)
  have eq : (∑ i ∈ range n, (f i - f (i+1))) = f 0 - f n := by
    rw [← neg_sub (f n) (f 0), ← sum_range_sub f n, ← sum_neg_distrib];simp
  rw [eq] at le
  have cap : f 0 = (n:ℚ)^2 / 8 := by norm_num [f]
  have low : 0 ≤ f n := by unfold f;positivity
  have final : 8 * (∑ i ∈ range n, ((n/(2*i+5):ℕ):ℚ)^2) ≤ (n:ℚ)^2 := by linarith
  exact_mod_cast final

lemma strong_totient (n : ℕ) (hn : 7 ≤ n) :
    (n+1)^2 < 4 * (∑ i ∈ Icc 1 n, Nat.totient i) := by
  have grid := grid_cover n
  by_cases small : n < 74
  · by_cases ten : n=10
    · subst n;decide +kernel
    have tab : ∀ k : Fin 74, 7 ≤ k.val → k.val ≠ 10 →
        (k.val+1)^2 + 2*((k.val/2)^2+(k.val/3)^2+
          ∑ i ∈ range k.val, (k.val/(2*i+5))^2) < 2*k.val^2 := by
      decide +kernel
    have b := tab ⟨n,small⟩ hn ten
    simp only at b
    omega
  · have a := Nat.pow_le_pow_left (Nat.div_mul_le_self n 2) 2
    have b := Nat.pow_le_pow_left (Nat.div_mul_le_self n 3) 2
    have c := odd_tail n
    nlinarith [show 74 ≤ n by omega]

/-- Enough coprime residues below the edge cutoff. -/
def H1 : Prop :=
  ∀ n : ℕ, 60 ≤ n →
    (n+1).totient ≤ 4 * ((Icc 1 n).filter fun b =>
      (n+1).Coprime b ∧ (n+1)*b < ∑ i ∈ Icc 1 (n+1), Nat.totient i).card

/-- Restricted ordered unitary factorizations in a short interval. -/
def H2 : Prop :=
  let T := fun n => ∑ i ∈ Icc 1 n, Nat.totient i
  ∀ n : ℕ, 60 ≤ n →
    (n+1).totient ≤ 2 * ∑ m ∈ Ico (T n) (T (n+1)),
      (m.divisorsAntidiagonal.filter fun (a,b) => a ≤ n ∧ b ≤ n ∧ a.Coprime b).card

/-- Finite combined count, since the two contributions need not balance here. -/
def H3 : Prop :=
  let T := fun n => ∑ i ∈ Icc 1 n, Nat.totient i
  ∀ n : ℕ, 7 ≤ n → n < 60 →
    (n+1).totient ≤ 2 * ((Icc 1 n).filter fun b =>
      (n+1).Coprime b ∧ (n+1)*b < T (n+1)).card +
      ∑ m ∈ Ico (T n) (T (n+1)),
        (m.divisorsAntidiagonal.filter fun (a,b) => a ≤ n ∧ b ≤ n ∧ a.Coprime b).card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a262669_R1.H2 := by
  intro edge strip initial
  unfold OMA.R_oeis_a262669_R1.H2
  intro T pairs long n
  by_cases small : n < 7
  · interval_cases n <;> decide +kernel
  have hn : 7 ≤ n := by omega
  have lower : (n+1)^2 < 4*T n := strong_totient n hn
  let E := (Icc 1 n).filter fun b => (n+1).Coprime b ∧ (n+1)*b < T (n+1)
  let F := fun m : ℕ => m.divisorsAntidiagonal.filter fun (a,b) =>
    a ≤ n ∧ b ≤ n ∧ a.Coprime b
  let S := Ico (T n) (T (n+1))
  have numeric : (n+1).totient ≤ 2*E.card + ∑ m ∈ S, (F m).card := by
    by_cases h : n < 60
    · exact initial n hn h
    have e : (n+1).totient ≤ 4*E.card := edge n (by omega)
    have s : (n+1).totient ≤ 2*∑ m ∈ S, (F m).card := strip n (by omega)
    omega
  refine le_trans ?_ (le_trans numeric ?_)
  · rw [Nat.totient_eq_card_coprime]
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨a,b⟩ h
      simp only [SetLike.mem_coe,long,pairs,mem_filter,mem_product,mem_Icc] at h
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by dsimp;omega),?_⟩
      rw [← h.2]
      exact Nat.coprime_self_add_left.mpr h.1.1.2.1.symm
    · rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
      have l : a+b=n+1 := (mem_filter.mp h).2
      have r : c+d=n+1 := (mem_filter.mp k).2
      simp only [Prod.mk.injEq] at *
      omega
  let A := {n+1} ×ˢ E
  let B := E ×ˢ {n+1}
  let C := S.biUnion F
  have ab : Disjoint A B := by
    rw [disjoint_left]
    rintro ⟨a,b⟩ h k
    simp [A,B,E] at h k
    omega
  have abc : Disjoint (A ∪ B) C := by
    rw [disjoint_left]
    rintro ⟨a,b⟩ h k
    obtain ⟨m,_,hm⟩ := mem_biUnion.mp k
    have f : a ≤ n ∧ b ≤ n ∧ a.Coprime b := (mem_filter.mp hm).2
    simp [A,B] at h
    omega
  have cc : C.card = ∑ m ∈ S, (F m).card := by
    apply card_biUnion
    intro i _ j _ ne
    change Disjoint (F i) (F j)
    rw [disjoint_left]
    intro p h k
    exact ne ((Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp h).1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp k).1).1)
  have count : (A ∪ B ∪ C).card = 2*E.card + ∑ m ∈ S, (F m).card := by
    rw [card_union_of_disjoint abc,card_union_of_disjoint ab,cc]
    simp [A,B,two_mul]
  rw [← count]
  apply card_le_card
  rintro ⟨a,b⟩ h
  simp only [long,pairs,mem_filter,mem_product,mem_Icc]
  rcases mem_union.mp h with h|h
  · simp only [A,B,E,mem_union,mem_product,mem_singleton,mem_filter,mem_Icc] at h
    rcases h with ⟨rfl,⟨lo,hi⟩,cp,lt⟩|⟨⟨⟨lo,hi⟩,cp,lt⟩,rfl⟩
    · exact ⟨⟨⟨⟨⟨by omega,le_rfl⟩,lo,by omega⟩,cp,by omega⟩,lt⟩,Or.inl rfl⟩
    · exact ⟨⟨⟨⟨⟨lo,by omega⟩,⟨by omega,le_rfl⟩⟩,cp.symm,by omega⟩,by rwa [mul_comm]⟩,
        Or.inr (Or.inl rfl)⟩
  obtain ⟨m,hs,hf⟩ := mem_biUnion.mp h
  simp only [F,mem_filter,Nat.mem_divisorsAntidiagonal] at hf
  obtain ⟨⟨rfl,nz⟩,ha,hb,cp⟩ := hf
  obtain ⟨lo,hi⟩ := mem_Ico.mp hs
  have pos := Nat.pos_of_ne_zero nz
  have apos : 0 < a := Nat.pos_of_mul_pos_right pos
  have bpos : 0 < b := Nat.pos_of_mul_pos_left pos
  have large : n+1 < a+b := by
    by_contra! le
    nlinarith only [lower,lo,Nat.pow_le_pow_left le 2,sq_nonneg ((a:ℤ)-b)]
  exact ⟨⟨⟨⟨⟨apos,by omega⟩,bpos,by omega⟩,cp,large⟩,hi⟩,Or.inr (Or.inr lo)⟩

end OMA.R_oeis_a262669_R1_H2_R1
