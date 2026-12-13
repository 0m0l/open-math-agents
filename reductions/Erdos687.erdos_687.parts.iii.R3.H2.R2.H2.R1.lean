import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H2_R2

/-! Truncating the Jacobsthal sieve. A fixed wheel makes the loss from the
last multiplicative band arbitrarily small on the scale L π(x)/x. -/
namespace OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R2_H2_R1
open Finset Nat Real Filter


/-- Uniform bound for the loss on passing from x/D to x. -/
def H1 : Prop := ∀ D C : ℕ, 2 ≤ D → ∃ W : ℕ, 0 < W ∧
    ∀ x b L : ℕ, D*W ≤ x → W*x ≤ L →
    C*x*(((Icc 1 L).filter fun m => (b+m).Coprime (primorial (x/D))) \ ((Icc 1 L).filter fun m => (b+m).Coprime (primorial x))).card ≤ L*x.primeCounting

/-- Positive lower density on the prime scale for a truncated sieve.
The cutoff may be any fixed fraction at most one half. -/
def H2 : Prop := ∃ M D C : ℕ, 1 ≤ M ∧ 2 ≤ D ∧ ∀ W : ℕ, 0<W →
    ∀ ε > (0:ℝ), ∀ᶠ x : ℕ in atTop,
    let L := ⌈(x:ℝ)^(1+ε)⌉₊
    ∀ b : ℕ, L^3<b^2 → 2*b+L<primorial x →
      (∀ c : ℕ, c+W*x≤L → ∃ p∈primesLE x, M*p≤x ∧ ¬p∣b+c) →
      L*x.primeCounting < C*x*(((Icc 1 L).filter fun m => (b+m).Coprime (primorial (x/D)))).card

theorem class_capacity {S : Finset ℕ} {L H M : ℕ}
    (bounds : ∀ n∈S, L≤n ∧ n≤H) (same : ∀ n∈S, ∀ m∈S, n ≡ m [MOD M]) :
    S.card ≤ (H-L)/M+1 := by
  let f := fun n : ℕ => (n-L)/M
  have mp : Set.MapsTo f S (range ((H-L)/M+1)) := by
    intro n hn
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (bounds n hn).2 L))
  have inj : (S : Set ℕ).InjOn f := by
    intro n hn m hm eql
    have nL := (bounds n hn).1
    have mL := (bounds m hm).1
    have co : n-L ≡ m-L [MOD M] := Nat.ModEq.add_left_cancel' L
      (by simpa only [Nat.add_sub_of_le nL,Nat.add_sub_of_le mL,Nat.add_sub_cancel_left,
        Nat.add_sub_of_le] using same n hn m hm)
    change (n-L)%M=(m-L)%M at co
    change (n-L)/M=(m-L)/M at eql
    have h : n-L=m-L := by rw [←Nat.mod_add_div (n-L) M,co,eql,Nat.mod_add_div]
    omega
  simpa only [card_range] using card_le_card_of_injOn f mp inj

theorem band_loss : H1 := by
  classical
  intro D C hD
  obtain ⟨W,hW,thin⟩ := OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R2.thin_wheel (C*(D+1))
  refine ⟨W,hW,?_⟩
  intro x b L hx hL
  have wz : W ≤ x/D := (Nat.le_div_iff_mul_le (by omega : 0<D)).mpr (by rwa [mul_comm])
  let S := ((Icc 1 L).filter fun m => (b+m).Coprime (primorial (x/D))) \ ((Icc 1 L).filter fun m => (b+m).Coprime (primorial x))
  let E := (primesLE x).filter fun p => x/D < p
  let hits := fun p : ℕ => S.filter fun m => p ∣ b+m
  have sub : S ⊆ E.biUnion hits := by
    intro m hm
    obtain ⟨ok,out⟩ := mem_sdiff.mp hm
    obtain ⟨bounds,cp⟩ := mem_filter.mp ok
    have bad : ¬(b+m).Coprime (primorial x) := fun h => out (mem_filter.mpr ⟨bounds,h⟩)
    obtain ⟨p,pp,pm,px⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have big : x/D < p := lt_of_not_ge fun le =>
      (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pm,pp.dvd_primorial_iff.mpr le⟩) cp
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_primesLE.mpr
      ⟨pp.dvd_primorial_iff.mp px,pp⟩,big⟩,mem_filter.mpr ⟨hm,pm⟩⟩
  have cap (p : ℕ) (hp : p∈E) : C*x*(hits p).card ≤ L := by
    obtain ⟨px,big⟩ := mem_filter.mp hp
    have cw : W.Coprime p := ((mem_primesLE.mp px).2.coprime_iff_not_dvd.mpr
      fun d => (Nat.le_of_dvd hW d).not_gt (wz.trans_lt big)).symm
    let units := (range W).filter fun r => W.Coprime r
    let fiber := fun r : ℕ => (hits p).filter fun m => (b+m)%W=r
    have cover : hits p ⊆ units.biUnion fiber := by
      intro m hm
      have cp := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hm).1).1).2
      have co : (b+m).Coprime W := by
        by_contra bad
        obtain ⟨q,qp,qm,qw⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,qp,qm,
          qp.dvd_primorial_iff.mpr ((Nat.le_of_dvd hW qw).trans wz)⟩) cp
      exact mem_biUnion.mpr ⟨(b+m)%W,mem_filter.mpr ⟨mem_range.mpr (mod_lt _ hW),
        ((ZMod.coprime_mod_iff_coprime _ _).mpr co).symm⟩,mem_filter.mpr ⟨hm,rfl⟩⟩
    let k := L/(W*p)
    have each (r : ℕ) : (fiber r).card ≤ k+1 := by
      unfold k
      rw [← Nat.sub_zero L]
      apply class_capacity
      · intro m hm
        exact ⟨Nat.zero_le _,(mem_Icc.mp (mem_filter.mp
          (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).1).2⟩
      · intro n hn m hm
        obtain ⟨a,u⟩ := mem_filter.mp hn
        obtain ⟨d,v⟩ := mem_filter.mp hm
        apply Nat.ModEq.add_left_cancel' b
        exact (Nat.modEq_and_modEq_iff_modEq_mul cw).mp ⟨u.trans v.symm,
          (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp a).2).trans
            (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp d).2).symm⟩
    have count : (hits p).card ≤ W.totient*(k+1) := by
      calc _ ≤ (units.biUnion fiber).card := card_le_card cover
           _ ≤ ∑ r∈units, (fiber r).card := card_biUnion_le
           _ ≤ ∑ _r∈units, (k+1) := sum_le_sum fun r _ => each r
           _ = _ := by simp [units,Nat.totient_eq_card_coprime]
    have xp : x ≤ D*p := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0<D)).mp big
      rw [mul_comm] at this
      exact this.le
    have bound : W*x*(k+1) ≤ (D+1)*L := by
      calc _ = W*x*k + W*x := by ring
           _ ≤ W*(D*p)*k + L := Nat.add_le_add
             (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ xp)) hL
           _ = D*(L/(W*p)*(W*p)) + L := by unfold k; ring
           _ ≤ D*L + L := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) le_rfl
           _ = _ := by ring
    apply Nat.le_of_mul_le_mul_left _ hW
    calc _ ≤ W*(C*x*(W.totient*(k+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ count)
         _ = C*W.totient*(W*x*(k+1)) := by ring
         _ ≤ C*W.totient*((D+1)*L) := Nat.mul_le_mul_left _ bound
         _ = C*(D+1)*W.totient*L := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ thin.le
  calc C*x*S.card ≤ C*x*(E.biUnion hits).card := Nat.mul_le_mul_left _ (card_le_card sub)
       _ ≤ C*x*(∑ p∈E, (hits p).card) := Nat.mul_le_mul_left _ card_biUnion_le
       _ = ∑ p∈E, C*x*(hits p).card := Finset.mul_sum ..
       _ ≤ ∑ _p∈E, L := sum_le_sum cap
       _ = L*E.card := by simp [mul_comm]
       _ ≤ _ := Nat.mul_le_mul_left _ (by rw [← Nat.primesLE_card_eq_primeCounting]
                                          exact card_le_card (filter_subset _ _))

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R2.H2 := by
  intro loss lower
  obtain ⟨M,D,C,hM,hD,h⟩ := lower
  obtain ⟨A,hA,cap⟩ := loss D C hD
  refine ⟨M,hM,?_⟩
  intro W hW ε hε
  have growth : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [h W hW ε hε, eventually_ge_atTop (D*A), eventually_ge_atTop 1,
    (tendsto_atTop.mp growth) A] with x lo hx hx1 hg
  let L := ⌈(x:ℝ)^(1+ε)⌉₊
  have pos : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have room : A*x ≤ L := by
    have hreal : ((A*x : ℕ):ℝ) ≤ (L:ℝ) := by
      calc _ = (x:ℝ)*A := by push_cast; ring
           _ ≤ (x:ℝ)*(x:ℝ)^ε := mul_le_mul_of_nonneg_left hg pos.le
           _ = (x:ℝ)^(1+ε) := by rw [Real.rpow_add pos,Real.rpow_one]
           _ ≤ _ := Nat.le_ceil _
    exact_mod_cast hreal
  dsimp only
  intro b hb ht far
  by_contra none
  have empty : ((Icc 1 L).filter fun m => (b+m).Coprime (primorial x)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    exact none ⟨m,(mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
  have upper := cap x b L hx room
  rw [empty,sdiff_empty] at upper
  exact (lo b hb ht far).not_ge upper

end OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R2_H2_R1
