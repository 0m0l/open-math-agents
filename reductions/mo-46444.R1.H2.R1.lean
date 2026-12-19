import OMAReductions.R_mo_46444_R1
import Mathlib

/-!
# Coding the abelian part of the group count

Credit: @qixingyiguan

At each order n > 1 choose a fixed prime p dividing n. Split off one cyclic
factor of order p^(k+1) and encode its complement recursively by j. The
positive code 2^k (2j+1) is below n. Its 2-adic valuation recovers k, so a
decoder needs no uniqueness theorem for the primary decomposition.
-/

namespace OMA.R_mo_46444_R1_H2_R1
open OMA.S_mo_46444

/-- There are fewer than n distinct abelian group types of order n. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ∀ (G : Fin n → Type) [∀ i, AddCommGroup (G i)],
    (∀ i, Nat.card (G i) = n) →
    ∃ i j, i ≠ j ∧ Nonempty (G i ≃+ G j)

/-- The remaining orders admit a nonabelian group. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    (∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ∃ x y : G, x*y ≠ y*x) →
    ¬ HasGnu n n

lemma split_factor (G : Type) [AddCommGroup G] [Finite G] (p : ℕ)
    (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ (k : ℕ) (K : AddCommGrpCat.{0}), Nonempty (G ≃+ ZMod (p^(k+1)) × K) := by
  classical
  obtain ⟨ι, fi, q, hq, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let g := f.trans (DirectSum.addEquivProd _)
  have dvd : p ∣ ∏ i : ι, q i ^ e i := by
    rw [Nat.card_congr g.toEquiv, Nat.card_pi] at hd
    simpa only [Nat.card_zmod] using hd
  obtain ⟨i,_,hi⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff
    (fun j => q j ^ e j)).mp dvd
  have eq : q i = p :=
    ((Nat.dvd_prime (hq i)).mp (hp.dvd_of_dvd_pow hi) |>.resolve_left hp.ne_one).symm
  have pos : e i ≠ 0 := by
    intro z
    rw [z,pow_zero] at hi
    exact hp.not_dvd_one hi
  let A := fun j => ZMod (q j ^ e j)
  let K := (j : {j : ι // j ≠ i}) → A j.val
  let split : ((j : ι) → A j) ≃+ A i × K :=
    { Equiv.piSplitAt i A with map_add' := fun _ _ => rfl }
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos
  refine ⟨k,AddCommGrpCat.of K,?_⟩
  have iso : Nonempty (G ≃+ ZMod (q i ^ e i) × K) := ⟨g.trans split⟩
  rw [eq,hk] at iso
  exact iso

lemma encode_injective :
    Function.Injective (fun x : ℕ × ℕ => 2^x.1 * (2*x.2+1)) := by
  have recover (k j : ℕ) : (2^k * (2*j+1)).factorization 2 = k := by
    rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd (by omega)]
    simp
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  change 2^k * (2*i+1) = 2^l * (2*j+1) at h
  have eq := congrArg (fun n : ℕ => n.factorization 2) h
  simp only [recover] at eq
  subst l
  have h' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k) h
  have : i = j := by omega
  subst j
  rfl

/-- A list indexed by codes below n covers all types. Index 0 is spare for n > 1. -/
lemma decoder (n : ℕ) (hn : 0 < n) :
    ∃ D : ℕ → AddCommGrpCat.{0}, ∀ (G : Type) [AddCommGroup G], Nat.card G = n →
      ∃ j : ℕ, j < n ∧ (1 < n → 0 < j) ∧ Nonempty (G ≃+ D j) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · subst n
      refine ⟨fun _ => AddCommGrpCat.of (ZMod 1), ?_⟩
      intro G _ card
      let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp card).1
      refine ⟨0,by omega,by omega,?_⟩
      have f : G ≃+ ZMod 1 :=
        { toFun := fun _ => 0, invFun := fun _ => 0
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _
          map_add' := fun _ _ => by simp }
      exact ⟨f⟩
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd one
    have sub (m : ℕ) : ∃ D : ℕ → AddCommGrpCat.{0}, 0 < m → m < n →
        ∀ (G : Type) [AddCommGroup G], Nat.card G = m →
          ∃ j : ℕ, j < m ∧ (1 < m → 0 < j) ∧ Nonempty (G ≃+ D j) := by
      by_cases h : 0 < m ∧ m < n
      · obtain ⟨D,d⟩ := ih m h.2 h.1
        exact ⟨D,fun _ _ => d⟩
      · exact ⟨fun _ => AddCommGrpCat.of (ZMod 1),fun a b => (h ⟨a,b⟩).elim⟩
    choose D hD using sub
    let enc := fun x : ℕ × ℕ => 2^x.1 * (2*x.2+1)
    let unpack (x : ℕ × ℕ) : AddCommGrpCat.{0} :=
      AddCommGrpCat.of (ZMod (p^(x.1+1)) × D (n / p^(x.1+1)) x.2)
    refine ⟨fun z => unpack (Function.invFun enc z),?_⟩
    intro G _ card
    let : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨k,K,⟨f⟩⟩ := split_factor G p hp (by rw [card]; exact dvd)
    have order : n = p^(k+1) * Nat.card K := by
      rw [← card,Nat.card_congr f.toEquiv,Nat.card_prod,Nat.card_zmod]
    have fac : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
    have mpos : 0 < Nat.card K := by
      by_contra! h
      rw [show Nat.card K = 0 by omega,mul_zero] at order
      omega
    have mlt : Nat.card K < n := by
      rw [order]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right fac mpos
    obtain ⟨j,hj,_,⟨g⟩⟩ := hD _ mpos mlt K rfl
    refine ⟨enc (k,j),?_,fun _ => by change 0 < 2^k * (2*j+1); positivity,?_⟩
    · change 2^k * (2*j+1) < n
      calc
        _ < 2^k * (2 * Nat.card K) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = 2^(k+1) * Nat.card K := by rw [pow_succ,mul_assoc]
        _ ≤ p^(k+1) * Nat.card K := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.two_le _)
        _ = n := order.symm
    · have inv : Function.LeftInverse (Function.invFun enc) enc :=
        Function.leftInverse_invFun encode_injective
      change Nonempty (G ≃+ unpack (Function.invFun enc (enc (k,j))))
      rw [inv (k,j)]
      change Nonempty (G ≃+ ZMod (p^(k+1)) × D (n / p^(k+1)) j)
      have div : n / p^(k+1) = Nat.card K := by
        rw [order,Nat.mul_div_cancel_left _ (by omega : 0 < p^(k+1))]
      rw [div]
      exact ⟨f.trans ((AddEquiv.refl _).prodCongr g)⟩

theorem H1_holds : H1 := by
  classical
  intro n hn G inst card
  obtain ⟨D,hD⟩ := decoder n (by omega)
  choose j hj pos iso using fun i => hD (G i) (card i)
  let code : Fin n → Fin n := fun i => ⟨j i,hj i⟩
  by_contra bad
  have inj : Function.Injective code := by
    intro i k h
    have eq : j i = j k := congrArg Fin.val h
    obtain ⟨f⟩ := iso i
    obtain ⟨g⟩ := iso k
    rw [eq] at f
    by_contra ne
    exact bad ⟨i,k,ne,⟨f.trans g.symm⟩⟩
  obtain ⟨i,h⟩ := Finite.surjective_of_injective inj (⟨0,by omega⟩ : Fin n)
  exact (pos i hn).ne' (congrArg Fin.val h)

theorem main : H1 → H2 → OMA.R_mo_46444_R1.H2 := by
  classical
  rintro ab other n hn _ count
  by_cases h : ∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ∃ x y : G, x*y ≠ y*x
  · exact other n hn h count
  obtain ⟨G,inst,card,distinct,_⟩ := count
  let c (i : Fin n) : CommGroup (G i) :=
    { inst i with
      mul_comm := fun x y => Classical.byContradiction (fun ne => h ⟨G i,inst i,card i,x,y,ne⟩) }
  obtain ⟨i,j,ne,⟨e⟩⟩ := ab n hn (fun i => Additive (G i)) (fun i => card i)
  exact ne (distinct i j ⟨MulEquiv.toAdditive.symm e⟩)

end OMA.R_mo_46444_R1_H2_R1

