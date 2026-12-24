import OMAStatements.S_mo_218776
open OMA.S_mo_218776 AlgebraicGeometry CategoryTheory
namespace OMA_Helpers

lemma expandPow {R : Type} [CommRing R] (x : R) (n : ℕ) :
    ∃ c : R, x^n - 1 = (n:R)*(x-1) + (x-1)^2*c := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨x*c+n, ?_⟩
    rw [pow_succ, Nat.cast_succ]
    linear_combination x*h

lemma cert {R : Type} [CommRing R] (x : R) (n r : ℕ) (h : x^(n^(r+1)) = 1) :
    (x-1)^(r+2) ∣ (x^(n^r)-1)^2 := by
  rw [pow_succ, pow_mul] at h
  let y := x^(n^r)-1
  obtain ⟨c,hc⟩ := expandPow (x^(n^r)) n
  rw [h, sub_self] at hc
  obtain ⟨d,hd⟩ : x-1 ∣ y := by
    simpa [y] using sub_dvd_pow_sub_pow x (1:R) (n^r)
  have hn : (n:R)*y = (x-1)*y*(-d*c) := by
    change 0 = (n:R)*y + y^2*c at hc
    rw [hd] at *
    linear_combination -hc
  have aux (k i : ℕ) : (x-1)^(k+i+2) ∣ (x^(n^k)-1)*((n:R)^i*y) := by
    induction k generalizing i with
    | zero =>
      rw [pow_zero, pow_one, zero_add]
      have he : (n:R)^i*y = (x-1)^i*y*(-d*c)^i := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ, mul_assoc, hn, pow_succ, pow_succ]
          linear_combination (x-1)*(-d*c)*ih
      rw [he, hd]
      exact ⟨d*(-d*c)^i, by rw [pow_add]; ring⟩
    | succ k ih =>
      obtain ⟨e,he⟩ := expandPow (x^(n^k)) n
      obtain ⟨f,hf⟩ : x-1 ∣ x^(n^k)-1 := by
        simpa using sub_dvd_pow_sub_pow x (1:R) (n^k)
      rw [pow_succ n, pow_mul, he, add_mul]
      apply dvd_add
      · convert ih (i+1) using 1
        · ring_nf
        · rw [pow_succ]; ring
      · obtain ⟨g,hg⟩ := ih i
        refine ⟨f*e*g, ?_⟩
        rw [show k+1+i+2 = k+i+2+1 by omega, pow_succ]
        linear_combination (x^(n^k)-1)*e*hg + (x-1)^(k+i+2)*e*g*hf
  simpa [y, sq] using aux r 0

variable {G : Type} [AddCommGroup G]

lemma points (a b : G) (n r : ℕ) (ha : n • a = 0) (hb : (n^r) • b = a) :
    (point b - 1)^(r+2) ∣ (point a - 1)^2 := by
  have hp (m : ℕ) : point b ^ m = point (m • b) := by
    rw [point, point, ofAdd_nsmul, map_pow]
  have h := cert (point b) n r (by
    rw [hp, pow_succ', mul_smul, hb, ha, point, ofAdd_zero, map_one])
  rwa [hp, hb] at h

variable {X : Scheme.{0}} {T : G → (X ≅ X)}

lemma trMul (ht : acts T) (a b : G) (Z : OMA.S_mo_218776.Cycle X) :
    tr T (a+b) Z = tr T a (tr T b Z) := by
  change Finsupp.mapDomain (T (a+b)).hom Z =
    Finsupp.mapDomain (T a).hom (Finsupp.mapDomain (T b).hom Z)
  rw [← Finsupp.mapDomain_comp]
  exact congrArg (fun f : X → X => Z.mapDomain f) (funext (ht.2 a b))

lemma trZero (ht : acts T) : tr T 0 = 1 := by
  apply LinearMap.ext
  intro Z
  change Finsupp.mapDomain (T 0).hom Z = Z
  rw [show ⇑(T 0).hom = id from funext ht.1, Finsupp.mapDomain_id]

lemma moved (ht : acts T) (hr : roots G) {r : ℕ} (hb : bloch T r)
    (Z : OMA.S_mo_218776.Cycle X) (a : G) (ha : a ∈ torsionPoints G) :
    move T a Z - Z ∈ relations X := by
  obtain ⟨n,hn,ha⟩ := ha
  obtain ⟨b,hb'⟩ := hr (n^r) (pow_ne_zero _ hn) a
  obtain ⟨u,hu⟩ := points a b n r ha hb'
  let F : Multiplicative G →* Module.End ℤ (OMA.S_mo_218776.Cycle X) :=
    { toFun := fun g => tr T g.toAdd
      map_one' := trZero ht
      map_mul' := fun g h => LinearMap.ext (trMul ht g.toAdd h.toAdd) }
  let L := AddMonoidAlgebra.lift ℤ (Module.End ℤ (OMA.S_mo_218776.Cycle X)) G F
  have hp (g : G) : L (point g) = tr T g := by
    unfold L point
    rw [AddMonoidAlgebra.lift_of]
    rfl
  have he := congrArg L hu
  simp only [map_pow, map_sub, map_one, hp, map_mul] at he
  have hm := (relations X).neg_mem (hb b (L u Z))
  rw [← Module.End.mul_apply, ← he, sq, Module.End.mul_apply] at hm
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub] at hm
  unfold move
  rw [trMul ht, two_smul]
  convert hm using 1
  abel

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_218776.main := by
  refine ⟨fun _ _ => cert, fun _ _ => points, ?_⟩
  intro G _ X T r ht hr hb
  have hm := moved ht hr hb
  classical
  have good (Y Z : OMA.S_mo_218776.Cycle X) (a : G) (ha : a ∈ torsionPoints G)
      (h : meet Y (tr T a Z)) (h' : meet Y (tr T (a+a) Z)) : works T Y Z a := by
    refine ⟨h,h',?_,hm Z a ha⟩
    intro y hy z hz
    rcases Finset.mem_union.mp (Finsupp.support_sub hz) with hz | hz
    · exact h y hy z (Finsupp.support_smul hz)
    · exact h' y hy z hz
  refine ⟨hm, ?_, ?_, ?_⟩
  · intro Y Z n hn S B hs hg hc
    by_contra he
    have sub : (S \ B).image (fun a => a+a) ⊆ B := by
      intro c h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha,hna⟩ := Finset.mem_sdiff.mp ha
      have h0 := (hs a).mp ha
      by_contra hbad
      exact he ⟨a,ha,good Y Z a ⟨n,by obtain ⟨k,rfl⟩ := hn; omega,h0⟩ (hg a ha hna)
        (hg _ ((hs _).mpr (by rw [smul_add,h0,zero_add])) hbad)⟩
    have hcard := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn] at hcard
    · have := Finset.le_card_sdiff B S
      omega
    · intro a ha b hb' heq
      change a+a = b+b at heq
      obtain ⟨k,rfl⟩ := hn
      have h1 := (hs a).mp (Finset.mem_sdiff.mp ha).1
      have h2 := (hs b).mp (Finset.mem_sdiff.mp hb').1
      rw [mul_comm, add_smul, one_smul, mul_smul, two_smul, heq] at h1
      rw [mul_comm, add_smul, one_smul, mul_smul, two_smul] at h2
      exact add_left_cancel (h1.trans h2.symm)
  · intro _ _ hd hc Y Z hp
    obtain ⟨U,hu,⟨u,hum⟩,hg⟩ := hp
    obtain ⟨b,hb'⟩ := hr 2 (by decide) u
    change 2 • b = u at hb'
    rw [two_smul] at hb'
    let V := (fun a : G => a+a) ⁻¹' U
    have hv : IsOpen V := hu.preimage hc
    have hi := PreirreducibleSpace.isPreirreducible_univ U V hu hv ⟨u,Set.mem_univ _,hum⟩
      ⟨b,Set.mem_univ _,show b+b ∈ U from hb'.symm ▸ hum⟩
    rw [Set.univ_inter] at hi
    obtain ⟨a,ha,ha'⟩ := hd.exists_mem_open (hu.inter hv) hi
    exact ⟨a,ha,good Y Z a ha (hg _ ha'.1) (hg _ ha'.2)⟩
  · intro Z S w hw hs
    let q := QuotientAddGroup.mk' (relations X)
    let f := fun a : G => q (tr T a Z)
    have mid (x d : G) (hd : d ∈ AddCommGroup.torsion G) :
        f (d+x) + f (d+x) = f (d+d+x) + f x := by
      obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hd
      have h : q (move T d (tr T x Z) - tr T x Z) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr (hm _ d ⟨n,hn.ne',he⟩)
      rw [move, two_smul, ← trMul ht, ← trMul ht, map_sub, map_sub, map_add,
        sub_eq_zero, sub_eq_iff_eq_add'] at h
      exact h
    let A := AddCommGroup.torsion G
    have hadd (a b : A) :
        f ((a:G)+b) - q Z = (f a - q Z) + (f b - q Z) := by
      obtain ⟨m,hm'⟩ := hr 2 (by decide) ((a:G)+b)
      change 2 • m = (a:G)+b at hm'
      have hmt : m ∈ A := by
        obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (A.add_mem a.property b.property)
        exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨n*2,by omega,by rw [mul_smul,hm',he]⟩
      rw [two_smul] at hm'
      have h1 := mid 0 m hmt
      have h2 := mid a (m-a) (A.sub_mem hmt a.property)
      rw [add_zero, add_zero, hm'] at h1
      rw [sub_add_cancel, show m-(a:G)+(m-a)+a = (b:G) by
        rw [show m-(a:G)+(m-a)+a = m+m-a by abel, hm']; abel] at h2
      have h0 : f 0 = q Z := by simp [f,trZero ht]
      rw [h0] at h1
      have h3 := h1.symm.trans h2
      rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add.mpr h3]
      abel
    let F : A →+ _ := AddMonoidHom.mk' (fun a : A => f a - q Z) hadd
    have h := congrArg F hs
    rw [map_sum,map_zero] at h
    simp only [map_zsmul] at h
    simp only [show ∀ a : A, F a = f a - q Z from fun _ => rfl,
      zsmul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul] at h
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q _ = 0
    rw [map_sub,map_sum]
    simp only [map_zsmul]
    exact h
