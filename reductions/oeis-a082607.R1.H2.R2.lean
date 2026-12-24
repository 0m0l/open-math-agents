import OMAReductions.R_oeis_a082607_R1
/-!
Sparse-window reduction for A082607. Credit: qtyan0721.
The finite-neighbor observation is due to RiverMint78 and was formalized
by shika198610 in R1.H2.R1. The new ingredient is a uniform CRT packing.
For every missing b and each large R, EVERY admissible prime p > R
forces at least 2R+1 omissions among the multiples of p in [p²,R⁴p²].
Thus we need only a sparse subsequence of test windows. Both estimates
below allow growing exceptional sets and concern different events.
-/
namespace OMA.R_oeis_a082607_R1_H2_R2
open OMA.S_oeis_a082607 Finset

/-- Arbitrarily large test windows where all but at most R admissible
multiples have been adjacent to some term by a finite time. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA082607 a → ∀ L : ℕ,
  ∃ R p N : ℕ, L ≤ R ∧ R < p ∧ p.Prime ∧ InA008784 p ∧
    ∃ E : Finset ℕ, E.card ≤ R ∧ ∀ y : ℕ, InA008784 y → p ∣ y →
      p^2 ≤ y → y ≤ R^4*p^2 → y ∉ E → ∃ n ≤ N, ∃ s : ℕ, y*a n=s^2+1

/-- In sufficiently large test windows, at most R admissible multiples
were exposed but never selected. No bound on delay is assumed. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA082607 a → ∃ L : ℕ, ∀ R p : ℕ,
  L ≤ R → R < p → p.Prime → InA008784 p →
    ∃ F : Finset ℕ, F.card ≤ R ∧ ∀ y : ℕ, InA008784 y → p ∣ y →
      p^2 ≤ y → y ≤ R^4*p^2 → (∃ n s : ℕ, y*a n=s^2+1) →
      y ∉ Set.range a → y ∈ F

theorem root {b : ℕ} (h : InA008784 b) : ∃ r : ℕ, b ∣ r^2+1 := by
  obtain ⟨hp,x,hx⟩ := h
  let : NeZero b := ⟨by omega⟩
  refine ⟨x.val,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val,hx]
  simp

theorem crt_root {b p : ℕ} (hb : InA008784 b) (hp : InA008784 p)
    (prime : p.Prime) (lt : b < p) :
    ∃ r : ℕ, r < b*p ∧ b*p ∣ r^2+1 := by
  obtain ⟨u,hu⟩ := root hb
  obtain ⟨v,hv⟩ := root hp
  have co : b.Coprime p := (prime.coprime_iff_not_dvd.mpr
    (fun h => lt.not_ge (Nat.le_of_dvd hb.1 h))).symm
  let r := Nat.chineseRemainder co u v
  exact ⟨r,Nat.chineseRemainder_lt_mul co u v hb.1.ne' hp.1.ne',
    co.mul_dvd_of_dvd_of_dvd ((((r.property.1.pow 2).add_right 1).dvd_iff dvd_rfl).mpr hu)
      ((((r.property.2.pow 2).add_right 1).dvd_iff dvd_rfl).mpr hv)⟩

theorem large_neighbors_missed {a : ℕ → ℕ} (ha : IsA082607 a) {b : ℕ}
    (hm : b ∉ Set.range a) :
    ∃ K : ℕ, ∀ y ≥ K, (∃ s : ℕ, b*y=s^2+1) → y ∉ Set.range a := by
  have inj : Function.Injective a := by
    intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
      exact (ha.2 m).1.1 _ (by omega) eq
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
      exact (ha.2 m).1.1 _ (by omega) eq.symm
  have fin : {i : ℕ | ∃ s : ℕ, b*a i=s^2+1}.Finite := by
    have st : Function.Injective (fun i : ℕ => a (i+1)) := fun i j h => Nat.succ.inj (inj h)
    apply ((Set.finite_Iic b).preimage st.injOn).subset
    intro i hi
    exact (ha.2 i).2 ⟨fun j _ e => hm ⟨j,e⟩,hi⟩
  obtain ⟨K,hK⟩ := (fin.image a).bddAbove
  refine ⟨K+1,?_⟩
  rintro y hy he ⟨i,rfl⟩
  have hh : a i ≤ K := hK ⟨i,he,rfl⟩
  omega

theorem scale {b p R s : ℕ} (hb : 0 < b) (_hp : 0 < p)
    (large : 25*b ≤ R) (lo : b*p ≤ s) (hi : s < b*p*(2*R+2))
    {y : ℕ} (h : b*y=s^2+1) : p^2 ≤ y ∧ y ≤ R^4*p^2 := by
  have hr : 1 ≤ R := by omega
  have hc : b*(2*R+2)^2 ≤ R^4 := by
    have h1 := Nat.pow_le_pow_left (show 2*R+2 ≤ 5*R by omega) 2
    have h2 := Nat.mul_le_mul_left b h1
    have h3 := Nat.mul_le_mul_right (R^2) large
    have h4 := Nat.mul_le_mul_left (R^3) hr
    nlinarith only [h2,h3,h4]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hb
    have hs := Nat.pow_le_pow_left lo 2
    nlinarith only [hs,h,Nat.mul_le_mul_right (p^2) (show b≤b^2 by nlinarith)]
  · apply Nat.le_of_mul_le_mul_left _ hb
    have hs := Nat.mul_self_lt_mul_self hi
    have h1 := Nat.mul_le_mul_left (b*p^2) hc
    nlinarith only [hs,h,h1]

theorem pack_window {a : ℕ → ℕ} (ha : IsA082607 a) {b : ℕ}
    (hb : InA008784 b) (hm : b ∉ Set.range a) :
    ∃ L : ℕ, ∀ R p : ℕ, L ≤ R → R < p → p.Prime → InA008784 p →
    ∃ Y : Finset ℕ, Y.card=2*R+1 ∧ ∀ y ∈ Y, InA008784 y ∧ p ∣ y ∧
      p^2 ≤ y ∧ y ≤ R^4*p^2 ∧ y ∉ Set.range a := by
  obtain ⟨K,hK⟩ := large_neighbors_missed ha hm
  refine ⟨K+25*b,?_⟩
  intro R p hR hp prime had
  have bp := hb.1
  have pp := had.1
  obtain ⟨r,hr,hd⟩ := crt_root hb had prime (by omega)
  let s := fun i : ℕ => b*p*(i+1)+r
  let y := fun i : ℕ => ((s i)^2+1)/b
  have data (i : ℕ) : p ∣ y i ∧ b*y i=(s i)^2+1 := by
    have hmod : s i ≡ r [MOD b*p] := by
      unfold s
      simp [Nat.ModEq]
    have hdiv := (((hmod.pow 2).add_right 1).dvd_iff (dvd_refl (b*p))).mpr hd
    have hby : b*y i=(s i)^2+1 :=
      Nat.mul_div_cancel' (dvd_trans (dvd_mul_right b p) hdiv)
    refine ⟨?_,hby⟩
    rw [← hby] at hdiv
    exact (mul_dvd_mul_iff_left bp.ne').mp hdiv
  have inj : Function.Injective y := by
    intro i j e
    have h := (data i).2
    rw [e,(data j).2] at h
    have he : s i = s j := by nlinarith
    unfold s at he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos bp pp) (Nat.add_right_cancel he))
  refine ⟨(range (2*R+1)).image y,by rw [card_image_of_injective _ inj,card_range],?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have hi' := mem_range.mp hi
  obtain ⟨hdp,hy⟩ := data i
  have lo : b*p ≤ s i := by unfold s; rw [Nat.mul_succ]; omega
  have up : s i < b*p*(2*R+2) := by
    have h1 := Nat.mul_le_mul_left (b*p) (show i+1≤2*R+1 by omega)
    unfold s
    rw [show 2*R+2=2*R+1+1 by omega,Nat.mul_succ (b*p) (2*R+1)]
    omega
  obtain ⟨hlo,hhi⟩ := scale bp pp (by omega) lo up hy
  have py : p≤y i := le_trans (by nlinarith) hlo
  refine ⟨⟨by omega,(s i : ZMod (y i)),?_⟩,hdp,hlo,hhi,hK _ (by omega) ⟨_,hy⟩⟩
  apply eq_neg_of_add_eq_zero_left
  simpa using congrArg (fun n : ℕ => (n : ZMod (y i))) hy.symm

theorem main : H1 → H2 → OMA.R_oeis_a082607_R1.H2 := by
  intro exposed selected a ha b hb
  by_contra miss
  obtain ⟨K,hK⟩ := pack_window ha hb (show b ∉ Set.range a from miss)
  obtain ⟨L,hL⟩ := selected a ha
  obtain ⟨R,p,N,hR,hr,hp,had,E,hE,cover⟩ := exposed a ha (max K L)
  obtain ⟨F,hF,fail⟩ := hL R p (by omega) hr hp had
  obtain ⟨Y,hY,hy⟩ := hK R p (by omega) hr hp had
  have sub : Y ⊆ E ∪ F := by
    intro y h
    obtain ⟨hd,dvd,lo,hi,absent⟩ := hy y h
    by_cases he : y ∈ E
    · exact mem_union_left _ he
    obtain ⟨n,_,s,hs⟩ := cover y hd dvd lo hi he
    exact mem_union_right _ (fail y hd dvd lo hi ⟨n,s,hs⟩ absent)
  have := (card_le_card sub).trans (card_union_le E F)
  omega
end OMA.R_oeis_a082607_R1_H2_R2
