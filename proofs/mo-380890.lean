import OMAStatements.S_mo_380890

open OMA.S_mo_380890

namespace OMA_Helpers

variable {A : Type*} [AddCommGroup A] (B : A →+ A →+ ℤ)
variable (h : ∀ x y, B x y = B y x) (e s : ℤ) (d : A)
include h

lemma criterion :
    splitTest B e s d ↔ ∃ p q, congruent d p ∧ congruent d q ∧
      B p p = 3*s + 2*e ∧ B q q = 3*s - 2*e := by
  constructor
  · rintro ⟨a,b,⟨z,hz⟩,hab,hs⟩
    refine ⟨a+b,a-b,⟨z,hz⟩,⟨z-b,?_⟩,?_,?_⟩
    · rw [show d + (z-b) + (z-b) = d+z+z-b-b by abel, ← hz]
      abel
    all_goals simp [h b a]; linarith
  · rintro ⟨p,q,⟨u,rfl⟩,⟨v,rfl⟩,hp,hq⟩
    let a := d+u+v
    let b := u-v
    rw [show d+u+u = a+b by unfold a b; abel] at hp
    rw [show d+v+v = a-b by unfold a b; abel] at hq
    simp [h b a] at hp hq
    exact ⟨a,b,⟨u,by unfold a b; abel⟩,by linarith,by linarith⟩

lemma evenE (hc : characteristic B d) (ht : splitTest B e s d) : 2 ∣ e := by
  obtain ⟨a,b,⟨z,hz⟩,hab,_⟩ := ht
  have H := congrArg (B a) hz
  simp [h a d] at H
  have := hc a
  omega

lemma planeSol (hc : characteristic B d) (hd : B d d = 3*s + 2*e)
    (hp : hasPlane B) (he : 2 ∣ e) :
    ∃ a b, a+b = d ∧ B a b = e ∧ B a a + B b b = 3*s := by
  obtain ⟨x,y,hx,hy⟩ := hp
  obtain ⟨k,hk⟩ : 2 ∣ B d x := by simpa [hx] using hc x
  let z := (k-1) • y
  have hz : B x z = k-1 := by simp [z,hy]
  obtain ⟨m,hm⟩ : 2 ∣ e - (B d z - B z z) := by have := hc z; omega
  let a := m • x + z
  have ha : B a d - B a a = e := by
    simp [a, h x d, h z d, h z x, hx, hz, hk]
    linarith
  refine ⟨a,d-a,by abel,by simpa using ha,?_⟩
  simp [h d a]
  linarith

lemma oddPlane (hm : mixed B) (hd : ¬ 2 ∣ B d d) (hc : ¬ characteristic B d) :
    ∃ x y, B x x = 0 ∧ B x y = 1 ∧ ¬ 2 ∣ B d x := by
  obtain ⟨S,hs,⟨p,hp,pp⟩,⟨q,hq,qq⟩,sign,orth⟩ := hm
  by_contra hn
  have same (x : A) (hx : x ∈ S) (y : A) (hy : y ∈ S)
      (hne : B x x ≠ B y y) : 2 ∣ B d x + B d y := by
    have H := orth x hx y hy hne
    have X := sign x hx
    have Y := sign y hy
    by_contra ho
    apply hn
    refine ⟨x+y,if B x x = 1 then x else y,?_,?_,by simpa using ho⟩
    · simp [h y x,H]
      omega
    · split <;> simp [h y x,H] <;> omega
  have eqv (x : A) (hx : x ∈ S) : 2 ∣ B d x ↔ 2 ∣ B d p := by
    rcases sign x hx with H|H
    · have := same x hx q hq (by omega)
      have := same p hp q hq (by omega)
      omega
    · have := same x hx p hp (by omega)
      omega
  by_cases he : 2 ∣ B d p
  · apply hd
    have hdS : d ∈ AddSubgroup.closure S := by rw [hs]; trivial
    suffices ∀ t ∈ AddSubgroup.closure S, 2 ∣ B d t from this d hdS
    intro t ht
    induction ht using AddSubgroup.closure_induction with
    | mem x hx => exact (eqv x hx).mpr he
    | zero => simp
    | add x y _ _ u v => simp; omega
    | neg x _ u => simp; omega
  · apply hc
    intro x
    have hx : x ∈ AddSubgroup.closure S := by rw [hs]; trivial
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => have := eqv x hx; have := sign x hx; omega
    | zero => simp
    | add x y _ _ u v => simp [h y x]; omega
    | neg x _ u => simp; omega

lemma represent (x y : A) (hx : B x x = 0) (hy : B x y = 1)
    (ho : ¬ 2 ∣ B d x) (t : ℤ) (ht : 4 ∣ t - B d d) :
    ∃ p, congruent d p ∧ B p p = t := by
  obtain ⟨k,hk⟩ : 2 ∣ 1 - B d x := by omega
  obtain ⟨n,hn⟩ := ht
  let z := k • y
  have hz : B x z = k := by simp [z,hy]
  let m := n - B d z - B z z
  let u := z + m • x
  have hu : B d u + B u u = n := by
    simp [u,h z x,hx,hz]
    have hm : m = n - B d z - B z z := rfl
    linear_combination -m * hk + hm
  refine ⟨d+u+u,⟨u,rfl⟩,?_⟩
  simp [h u d]
  linarith

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_380890.main := by
  constructor
  · intro A inst B h e s d
    refine ⟨criterion B h e s d,evenE B h e s d,?_,?_⟩
    · intro hc hd hp
      have sol := planeSol B h e s d hc hd hp
      refine ⟨⟨evenE B h e s d hc,?_⟩,sol⟩
      intro he
      obtain ⟨a,b,hab,H,K⟩ := sol he
      exact ⟨a,b,⟨0,by simpa using hab⟩,H,K⟩
    · intro hm hs he
      constructor
      · intro ht
        refine ⟨?_,fun hc => he (evenE B h e s d hc ht)⟩
        obtain ⟨p,q,⟨u,rfl⟩,_,hp,_⟩ := (criterion B h e s d).mp ht
        simp [h u d] at hp
        omega
      · rintro ⟨ht,hc⟩
        obtain ⟨x,y,hx,hy,ho⟩ := oddPlane B h d hm (by omega) hc
        obtain ⟨p,hp,H⟩ := represent B h d x y hx hy ho (3*s+2*e) ht
        obtain ⟨q,hq,K⟩ := represent B h d x y hx hy ho (3*s-2*e) (by omega)
        exact (criterion B h e s d).mpr ⟨p,q,hp,hq,H,K⟩
  · intro r _ ho
    obtain ⟨k,hk⟩ : 2 ∣ r - 1 := by omega
    rw [show r = 2*k+1 by omega]
    refine ⟨(-6-k,-7-k,1),(6+k,7+k,0),⟨0,?_⟩,?_,?_⟩
    · ext <;> simp
    all_goals simp [block]; ring
