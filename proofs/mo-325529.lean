import OMAStatements.S_mo_325529
import Mathlib

-- Problem: mo-325529
-- Upstream: https://mathoverflow.net/questions/325529
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_325529
open OMA.S_mo_325529 Relation

abbrev Path (k : ℤ) := ReflTransGen (TorusDehnStep k)

lemma step (k x y s t : ℤ) (h : x*t-y*s = 1) :
    Path k (x,y) (x+k*s,y+k*t) := by
  apply ReflTransGen.single
  refine ⟨(s,t), Or.inl h, ?_⟩
  simp [torusOmega, h]

lemma flip (k x y s t : ℤ) (hk : k = 1 ∨ k = 2) (h : x*t-y*s = 1) :
    Path k (x,y) (-x,-y) := by
  rcases hk with rfl | rfl
  · have a := step 1 x y (s-x) (t-y) (by linarith)
    have b := step 1 s t (-x-s) (-y-t) (by linarith)
    simp only [one_mul, add_sub_cancel] at a b
    exact a.trans b
  · have b := step 2 (x+2*s) (y+2*t) (-x-s) (-y-t) (by linarith)
    convert (step 2 x y s t h).trans b using 2 <;> ring

def targets : Finset (ℤ × ℤ) := {(1,0),(0,1),(1,1)}

def Done (k x y : ℤ) : Prop :=
  ∃ z ∈ targets, (k = 1 → z = (1,0)) ∧ Path k (x,y) z

lemma back {k x y u v : ℤ} (p : Path k (x,y) (u,v)) (d : Done k u v) :
    Done k x y := by
  obtain ⟨z,hz,e,q⟩ := d
  exact ⟨z,hz,e,p.trans q⟩

lemma base (k x : ℤ) (hk : k = 1 ∨ k = 2) : Done k x 1 := by
  rcases hk with rfl | rfl
  · have p := step 1 x 1 (-1-x) (-1) (by ring)
    rw [show x+1*(-1-x) = -1 by ring, show (1:ℤ)+1*(-1) = 0 by ring] at p
    exact ⟨(1,0), by simp [targets], fun _ => rfl,
      p.trans (by simpa using flip 1 (-1) 0 0 (-1) (by decide) (by decide))⟩
  · induction heq : x.natAbs using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases a : x ≥ 2
      · have p := step 2 x 1 (-1) 0 (by ring)
        simp only [mul_zero, add_zero] at p
        exact back p (ih (x+2*(-1)).natAbs (by omega) _ rfl)
      by_cases b : x < 0
      · have p := step 2 x 1 (-x-1) (-1) (by ring)
        rw [show x+2*(-x-1) = -(x+2) by ring, show (1:ℤ)+2*(-1) = -1 by ring] at p
        have q := flip 2 (-(x+2)) (-1) 1 0 (by decide) (by ring)
        rw [neg_neg, neg_neg] at q
        apply back (p.trans q)
        by_cases c : x = -1
        · rw [c, show (-1:ℤ)+2 = 1 by decide]
          exact ⟨(1,1), by simp [targets], by simp, .refl⟩
        exact ih (x+2).natAbs (by omega) _ rfl
      exact ⟨(x,1), by have : x = 0 ∨ x = 1 := by omega
                       rcases this with rfl | rfl <;> simp [targets], by simp, .refl⟩

lemma reduce (k : ℤ) (hk : k = 1 ∨ k = 2) (x y s t : ℤ)
    (h : x*t-y*s = 1) : Done k x y := by
  induction heq : y.natAbs using Nat.strong_induction_on generalizing x y s t with
  | h n ih =>
    have pos (u v a b : ℤ) (hv : 0 ≤ v) (hn : v.natAbs = n)
        (e : u*b-v*a = 1) : Done k u v := by
      by_cases z : v = 0
      · subst v
        simp at e
        have hu : u ∣ 1 := ⟨b,e.symm⟩
        rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hu) with rfl | rfl
        · exact ⟨(1,0), by simp [targets], fun _ => rfl, .refl⟩
        exact ⟨(1,0), by simp [targets], fun _ => rfl,
          by simpa using flip k (-1) 0 0 (-1) hk (by decide)⟩
      by_cases o : v = 1
      · subst v
        exact base k u hk
      let r := (-b) % v
      let q := (-b) / v
      have er : r + v*q = -b := Int.emod_add_mul_ediv _ _
      have d : u*(-r)-v*(a+u*q) = 1 := by
        linear_combination e - u * er
      have hr : r ≠ 0 := by
        intro hr
        have dv : v ∣ 1 := ⟨-(a+u*q), by rw [hr] at d; linarith⟩
        have := Int.isUnit_iff.mp (isUnit_of_dvd_one dv)
        omega
      have lo : 0 ≤ r := Int.emod_nonneg _ z
      have hi : r < v := Int.emod_lt_of_pos _ (by omega)
      apply back (step k u v (a+u*q) (-r) d)
      apply ih (v+k*(-r)).natAbs (by rcases hk with rfl | rfl <;> omega)
        _ _ (a+u*q) (-r) _ rfl
      linarith
    by_cases hy : 0 ≤ y
    · exact pos x y s t hy heq h
    exact back (flip k x y s t hk h) (pos _ _ (-s) (-t) (by omega) (by omega) (by linarith))

lemma fromGcd (k : ℤ) (hk : k = 1 ∨ k = 2) (x y : ℤ) (h : x.gcd y = 1) :
    Done k x y := by
  apply reduce k hk x y (-x.gcdB y) (x.gcdA y)
  have e := Int.gcd_eq_gcd_ab x y
  rw [h] at e
  push_cast at e
  linarith

def parity (x : ℤ × ℤ) := (x.1 % 2, x.2 % 2)

lemma torusCount (S : Finset (ℤ × ℤ))
    (h : ∀ α : ℤ × ℤ, Int.gcd α.1 α.2 = 1 → ∃ γ ∈ S, Path 2 α γ) :
    3 ≤ S.card := by
  have sub : targets ⊆ S.image parity := by
    intro x hx
    have facts : x.1.gcd x.2 = 1 ∧ parity x = x := by
      simp [targets] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    obtain ⟨y,hy,p⟩ := h x facts.1
    refine Finset.mem_image.mpr ⟨y,hy,?_⟩
    clear hy
    induction p with
    | refl => exact facts.2
    | tail _ e ih =>
      obtain ⟨b,_,rfl⟩ := e
      rw [← ih]
      unfold parity
      simp only [Prod.mk.injEq]
      constructor <;> ring_nf <;> omega
  exact le_trans (show 3 = targets.card by decide).le
    ((Finset.card_le_card sub).trans Finset.card_image_le)

def liftPair (p : Fin 2 × Fin 2) : ℤ × ℤ := (p.1.val,p.2.val)

lemma prim {g : ℕ} (f : Fin g → Fin 2 × Fin 2) (hf : f ≠ 0) :
    IsPrimitiveH1 g (liftPair ∘ f) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  change f i ≠ (0,0) at hi
  have aux : ∀ p : Fin 2 × Fin 2, p ≠ (0,0) →
      ∃ b : ℤ × ℤ, torusOmega (liftPair p) b = 1 := by
    rintro ⟨a,b⟩ h
    fin_cases a <;> fin_cases b
    · exact (h rfl).elim
    · exact ⟨(-1,0), by decide⟩
    · exact ⟨(0,1), by decide⟩
    · exact ⟨(0,1), by decide⟩
  obtain ⟨b,hb⟩ := aux _ hi
  refine ⟨fun j => if j = i then b else 0, ?_⟩
  unfold genusOmega
  rw [Finset.sum_eq_single i]
  · simpa [torusOmega] using hb
  · intro j _ hj
    simp [hj]
  · simp

lemma preserve {g : ℕ} {x y : Fin g → ℤ × ℤ}
    (p : ReflTransGen (GenusDehnSqStep g) x y) :
    parity ∘ y = parity ∘ x := by
  induction p with
  | refl => rfl
  | tail _ e ih =>
    rw [← ih]
    obtain ⟨b,_,h⟩ := e
    funext i
    simp only [Function.comp_apply, h, parity, Prod.mk.injEq]
    constructor <;> ring_nf <;> omega

lemma count (g : ℕ) (S : Finset (Fin g → ℤ × ℤ))
    (h : ∀ α : Fin g → ℤ × ℤ, IsPrimitiveH1 g α →
      ∃ γ ∈ S, ReflTransGen (GenusDehnSqStep g) α γ) :
    2 ^ (2*g) - 1 ≤ S.card := by
  let T := (Finset.univ : Finset (Fin g → Fin 2 × Fin 2)).erase 0
  have ct : T.card = 2 ^ (2*g) - 1 := by
    unfold T
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [pow_mul]
  rw [← ct]
  refine le_trans ?_ (Finset.card_image_le (s := S) (f := fun x => parity ∘ x))
  apply Finset.card_le_card_of_injOn (fun f => parity ∘ (liftPair ∘ f))
  · intro f hf
    obtain ⟨y,hy,p⟩ := h _ (prim f (Finset.mem_erase.mp hf).1)
    exact Finset.mem_image.mpr ⟨y,hy,preserve p⟩
  · intro f _ j _ e
    funext i
    have inj : Function.Injective (parity ∘ liftPair) := by
      unfold Function.Injective
      decide
    exact inj (congrFun e i)

end OMA.Aux_mo_325529

theorem OMA.solution : type_of% @OMA.S_mo_325529.main := by
  refine ⟨?_, ?_, OMA.Aux_mo_325529.torusCount, OMA.Aux_mo_325529.count⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨z,_,e,p⟩ := OMA.Aux_mo_325529.fromGcd 1 (by decide) x y h
    rw [e rfl] at p
    exact p
  · rintro ⟨x,y⟩ h
    obtain ⟨z,hz,_,p⟩ := OMA.Aux_mo_325529.fromGcd 2 (by decide) x y h
    exact ⟨z,hz,p⟩
