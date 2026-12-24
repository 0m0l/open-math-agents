import OMAReductions.R_oeis_a271620_R1_H3_R1
import Mathlib

/-!
# Sharing Nim on a band of six rows

We use the absolute deviations times three, as in desk notes 1219232 and
2421818. The high-valuation bound is due to @TheBeems, note 2514924.
Here the low colors are computed together using triples ordered first by
sum and then by gap. We prove that every earlier triple sharing a label
can be reached, including the cases of repeated labels and zero.

The reduction needs only the triples (a, a+3r, 2a+3r) with r at most 5.
H2 is a check inside this restricted process. Once every label x has seen
all four colors by sum 2x+15, the omitted pairs cannot affect any low color.
H3 is then a question about the diagonal of the restricted process.

A computational approach to H2 and H3 keeps the incidence masks at labels
n-6, n-3, n, n+3, n+6 before sum 2n. Append the mask of n+9 from when it
was a sum. Process sums 2n and 2n+3, advancing to n+3. Check that the first
mask is full before discarding it. The two emitted sum masks are the inputs
of steps 2n-9 and 2n-6. Blocks of 128 steps starting at n=128k+9 thus emit
the inputs of blocks 2k and 2k+3. Closure on blocks and on initial-state
pairs for k and 2k gives 6421 blocks and 61 pairs, with zero possible high
diagonals at offset 125 after five second-child lifts. This computation
is motivation only. H2 and H3 explicitly retain the verification duties.
-/

namespace OMA.R_oeis_a271620_R1_H3_R1_H1_R1
open OMA.S_oeis_a271620

private theorem sortedPiles (p : Position) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p i ≤ p j ∧ p j ≤ p k := by
  by_cases h : p 0 ≤ p 1
  · by_cases g : p 1 ≤ p 2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h, g⟩
    by_cases f : p 0 ≤ p 2
    · exact ⟨0, 2, 1, by decide, by decide, by decide, f, by omega⟩
    exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h⟩
  by_cases g : p 0 ≤ p 2
  · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, g⟩
  by_cases f : p 1 ≤ p 2
  · exact ⟨1, 2, 0, by decide, by decide, by decide, f, by omega⟩
  exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩

private theorem third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  decide

private theorem orders : ∀ i j k u v w : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    u ≠ v → u ≠ w → v ≠ w →
    (u = i ∧ v = j ∧ w = k) ∨ (u = i ∧ v = k ∧ w = j) ∨
    (u = j ∧ v = i ∧ w = k) ∨ (u = j ∧ v = k ∧ w = i) ∨
    (u = k ∧ v = i ∧ w = j) ∨ (u = k ∧ v = j ∧ w = i) := by
  decide

/-- t is the absolute deviation of the stationary pile scaled by three,
and d is the difference of the other two piles. -/
private theorem geometry :
    ∃ T : Position → ℕ → ℕ → Prop,
      (∀ p, ∃ a r : ℕ, ∀ t d, T p t d ↔
        (t = a ∧ d = a+2*r) ∨ (t = a+3*r ∧ d = a+r) ∨ (t = 2*a+3*r ∧ d = r)) ∧
      (∀ n t d : ℕ, T ![0,0,n] t d ↔ (t = n ∧ d = n) ∨ (t = 2*n ∧ d = 0)) ∧
      (∀ p q, IsMove p q → ∃ t d e, T p t d ∧ T q t e ∧ e < d) ∧
      (∀ p t d e, T p t d → e < d → d % 2 = e % 2 → ∃ q, IsMove p q ∧ T q t e) := by
  let F := fun (x y z t d : ℕ) =>
    (2*x + t = y+z ∨ 2*x = y+z+t) ∧ (y+d=z ∨ y=z+d)
  let T := fun (p : Position) (t d : ℕ) =>
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ F (p i) (p j) (p k) t d
  have rot (p : Position) (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (t d : ℕ) : T p t d ↔ F (p i) (p j) (p k) t d ∨
        F (p j) (p i) (p k) t d ∨ F (p k) (p i) (p j) t d := by
    constructor
    · rintro ⟨u,v,w,uv,uw,vw,h⟩
      rcases orders i j k u v w ij ik jk uv uw vw with
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact .inl h
      · left; dsimp only [F] at *; omega
      · exact .inr (.inl h)
      · right; left; dsimp only [F] at *; omega
      · exact .inr (.inr h)
      · right; right; dsimp only [F] at *; omega
    · rintro (h|h|h)
      · exact ⟨i,j,k,ij,ik,jk,h⟩
      · exact ⟨j,i,k,ij.symm,jk,ik,h⟩
      · exact ⟨k,i,j,ik.symm,jk.symm,ij,h⟩
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨i,j,k,ij,ik,jk,h,g⟩ := sortedPiles p
    by_cases u : 2*p j ≤ p i + p k
    · refine ⟨p i + p k - 2*p j, p j - p i, fun t d => ?_⟩
      rw [rot p i j k ij ik jk]
      dsimp only [F]
      omega
    refine ⟨2*p j - (p i + p k), p k - p j, fun t d => ?_⟩
    rw [rot p i j k ij ik jk]
    dsimp only [F]
    omega
  · intro n t d
    rw [rot _ 0 1 2 (by decide) (by decide) (by decide)]
    change F 0 0 n t d ∨ F 0 0 n t d ∨ F n 0 0 t d ↔ _
    dsimp only [F]
    omega
  · rintro p q ⟨i,j,hij,k,hk,hb,hi,hj,fix⟩
    obtain ⟨l,li,lj⟩ := third i j hij
    have hl := fix l li lj
    refine ⟨(2*p l - (p i+p j)) + (p i+p j - 2*p l), p i-p j, q i-q j,
      ⟨l,i,j,li,lj,hij,?_⟩, ⟨l,i,j,li,lj,hij,?_⟩, ?_⟩
    · dsimp only [F]; omega
    · dsimp only [F]; omega
    · omega
  · rintro p t d e ⟨l,i,j,li,lj,hij,f⟩ lt par
    have go (a b : Fin 3) (la : l ≠ a) (lb : l ≠ b) (ab : a ≠ b)
        (hs : 2*p l+t = p a+p b ∨ 2*p l = p a+p b+t)
        (hd : p a = p b+d) : ∃ q, IsMove p q ∧ T q t e := by
      let k := (d-e)/2
      let q := fun x => if x = a then p a-k else if x = b then p b+k else p x
      have ha : q a = p a-k := by simp [q]
      have hb : q b = p b+k := by simp [q,ab.symm]
      have hl : q l = p l := by simp [q,la,lb]
      have hk : d = e + 2*k := by dsimp [k]; omega
      refine ⟨q, ⟨a,b,ab,k,by omega,by omega,ha,hb,?_⟩, l,a,b,la,lb,ab,?_⟩
      · intro x xa xb
        simp [q,xa,xb]
      · dsimp only [F]; omega
    rcases f with ⟨s,h|h⟩
    · exact go j i lj li hij.symm (by omega) (by omega)
    exact go i j li lj hij s h

/-- Moves are exactly the earlier triples with at least one label in common.
The parameters a,r describe the triple a, a+3r, 2a+3r. -/
private theorem graph :
    ∃ C : Position → ℕ → ℕ → Prop, (∀ n, C ![0,0,n] n 0) ∧
      ∀ p a r, C p a r →
      (∀ q, IsMove p q → ∃ b s, C q b s ∧
        (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) ∧
        ∃ t, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
          (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) ∧
      (∀ b s, (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) →
        (∃ t, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
          (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) →
        ∃ q, IsMove p q ∧ C q b s) := by
  obtain ⟨T,allT,row,fwd,rev⟩ := geometry
  let W := fun (a r t d : ℕ) =>
    (t = a ∧ d = a+2*r) ∨ (t = a+3*r ∧ d = a+r) ∨ (t = 2*a+3*r ∧ d = r)
  let C := fun (p : Position) (a r : ℕ) => ∀ t d, T p t d ↔ W a r t d
  have inv (a r t : ℕ) (h : t = a ∨ t = a+3*r ∨ t = 2*a+3*r) :
      ∃ d, W a r t d := by
    rcases h with h|h|h
    · exact ⟨_, .inl ⟨h,rfl⟩⟩
    · exact ⟨_, .inr (.inl ⟨h,rfl⟩)⟩
    exact ⟨_, .inr (.inr ⟨h,rfl⟩)⟩
  refine ⟨C, ?_, ?_⟩
  · intro n t d
    rw [row]
    dsimp only [W]
    omega
  intro p a r hp
  constructor
  · intro q hq
    obtain ⟨b,s,hb⟩ := allT q
    obtain ⟨t,d,e,hd,he,lt⟩ := fwd p q hq
    have pd := (hp t d).mp hd
    have qe := (hb t e).mp he
    dsimp only [W] at pd
    exact ⟨b,s,hb,by omega,t,by omega,by omega⟩
  · rintro b s smaller ⟨t,ta,tb⟩
    obtain ⟨d,hd⟩ := inv a r t ta
    obtain ⟨e,he⟩ := inv b s t tb
    have pd := (hp t d).mpr hd
    dsimp only [W] at hd he
    have lt : e < d := by omega
    have par : d % 2 = e % 2 := by omega
    obtain ⟨q,hq,qe⟩ := rev p t d e pd lt par
    obtain ⟨y,z,hy⟩ := allT q
    have h := (hy t e).mp qe
    have uy : y = b := by omega
    have uz : z = s := by omega
    subst y z
    exact ⟨q,hq,hy⟩

/-- Existence of the low-color greedy process restricted to six rows.
A value of four means that the first four colors are all blocked. -/
def H1 : Prop :=
  ∃ f : ℕ → ℕ → ℕ, (∀ a r : ℕ, r ≤ 5 → f a r ≤ 4 ∧
      ∀ c : ℕ, c < 4 → c ≤ f a r → (c < f a r ↔
        ∃ b s : ℕ, s ≤ 5 ∧ (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) ∧
          (∃ t : ℕ, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
            (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) ∧ f b s = c))

/-- Each label has seen every low color by the last possible sum in the band. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ → ℕ, (∀ a r : ℕ, r ≤ 5 → f a r ≤ 4 ∧
      ∀ c : ℕ, c < 4 → c ≤ f a r → (c < f a r ↔
        ∃ b s : ℕ, s ≤ 5 ∧ (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) ∧
          (∃ t : ℕ, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
            (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) ∧ f b s = c)) →
    ∀ x c : ℕ, c < 4 → ∃ b s : ℕ, s ≤ 5 ∧ 2*b+3*s ≤ 2*x+15 ∧
      (x = b ∨ x = b+3*s ∨ x = 2*b+3*s) ∧ f b s = c

/-- Only the diagonal of the restricted process is needed here. -/
def H3 : Prop :=
  ∀ f : ℕ → ℕ → ℕ, (∀ a r : ℕ, r ≤ 5 → f a r ≤ 4 ∧
      ∀ c : ℕ, c < 4 → c ≤ f a r → (c < f a r ↔
        ∃ b s : ℕ, s ≤ 5 ∧ (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) ∧
          (∃ t : ℕ, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
            (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) ∧ f b s = c)) →
    ∀ t : ℕ, f (4096*t) 0 < 4

theorem main : H1 → H2 → H3 → OMA.R_oeis_a271620_R1_H3_R1.H1 := by
  rintro ⟨f,hf⟩ filled loops g hg t
  obtain ⟨C,row,both⟩ := graph
  have full := filled f hf
  have loop := loops f hf t
  have agree (n : ℕ) : ∀ p a r, 7*(2*a+3*r) + min r 6 = n → C p a r →
      ∀ c : ℕ, c < 4 → (g p = c ↔ r ≤ 5 ∧ f a r = c) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p a r rank cp
      obtain ⟨forward,back⟩ := both p a r cp
      have avoid : ∀ q, IsMove p q → g q ≠ g p := (hg p).1
      -- A smaller value witnessed by an earlier triple in the band is an option.
      have block (b s : ℕ) (hs : s ≤ 5)
          (lt : 2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r))
          (touch : ∃ t, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
            (t = b ∨ t = b+3*s ∨ t = 2*b+3*s))
          (low : g p < 4) (eq : f b s = g p) : False := by
        obtain ⟨q,mv,cq⟩ := back b s lt touch
        have hq := ih (7*(2*b+3*s) + min s 6) (by omega) q b s rfl cq (g p) low
        exact avoid q mv (hq.mpr ⟨hs,eq⟩)
      by_cases band : r ≤ 5
      · obtain ⟨cap,check⟩ := hf a r band
        have lower : f a r ≤ g p := by
          by_contra! h
          have low : g p < 4 := by omega
          obtain ⟨b,s,hs,lt,touch,eq⟩ := (check _ low h.le).mp h
          exact block b s hs lt touch low eq
        have upper (low : f a r < 4) : g p ≤ f a r := by
          apply (hg p).2
          intro q mv eq
          obtain ⟨b,s,cq,lt,touch⟩ := forward q mv
          have hq := ih (7*(2*b+3*s) + min s 6) (by omega) q b s rfl cq (f a r) low
          obtain ⟨hs,ec⟩ := hq.mp eq
          exact lt_irrefl _ ((check _ low le_rfl).mpr ⟨b,s,hs,lt,touch,ec⟩)
        intro c hc
        constructor
        · intro eq
          exact ⟨band,le_antisymm (by omega) (by have := upper (by omega); omega)⟩
        · rintro ⟨_,eq⟩
          have := upper (by omega)
          omega
      -- Outside the band the smaller endpoint was already filled.
      intro c hc
      constructor
      · intro eq
        obtain ⟨b,s,hs,le,touch,hc'⟩ := full a c hc
        exact (block b s hs (.inl (by omega)) ⟨a,.inl rfl,touch⟩
          (by omega) (hc'.trans eq.symm)).elim
      exact fun h => (band h.1).elim
  have val := (agree _ _ _ _ rfl (row (4096*t)) _ loop).mpr ⟨by decide,rfl⟩
  omega

end OMA.R_oeis_a271620_R1_H3_R1_H1_R1
