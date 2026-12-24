import FormalConjectures.Wikipedia.SteinerSystem
import Mathlib
-- Problem: Steiner systems: infinitely many with t = 5
-- Reduction SteinerSystems.infinitely_many_steiner_t5.R2 of SteinerSystems.infinitely_many_steiner_t5
-- Credit: @gearashi
-- Source: https://github.com/methuku-git-hub/ordinary-designs-lean/tree/5cfa8c31c6c37b527ba1541de214ee1827c43cb7/OrdinaryDesigns
/-!
# Infinitely many Steiner systems with t = 5, from the existence of designs in four parts

The existence of designs, first proved by Keevash (arXiv:1401.3665), gives a system S(5, 6, n) for every large n that
satisfies the divisibility conditions. All n = 720 m + 6 satisfy them.

The four steps follow the public Lean development ordinary-designs-lean by Abhishek Methuku with OpenAI Codex
(Apache License 2.0, source above), which formalizes Hitting times for designs in random hypergraphs by Dong Yeap Kang,
Hyunwoo Lee and Abhishek Methuku. In one file that proof is far above the size limit, so it is cut at the three places
where few notions are needed. The statements below use no private definitions; the steps use these abbreviations.

* `f n r`: the r-subsets of n points; k-subsets are called blocks.
* `v A`: the set A of t-subsets is divisible: for every U with fewer than t points, C(k - |U|, t - |U|) divides the number
  of members of A that contain U.
* `N q M`: M is a small family: it does not contain the empty set, and every U has at most n/q points x with U ∪ {x} in M.
* `R n U s ν c G`: choose every embedding of w points into n points independently with probability 1 - exp (-s/μ), where
  μ is the number of embeddings for which a fixed t-subset lies in the image of U. With probability at least 1 - 1/c the
  chosen set Y is robust for G: for every V ⊆ Y that misses at most ν s n^t members of Y and whose members have pairwise
  fewer than t common points in their images, some S ⊆ V has property G. The images of U are the tiles.

`H1` is the deletion law, `H2` the pruning law, `H3` the reserve theorem and `H4` the iterative absorption.
-/

namespace OMA.R_SteinerSystems_infinitely_many_steiner_t5_R2

open Finset Filter Classical Real in
/-- Deletion law. For q and then for a tile size there are constants such that, for every small density s and all large n,
the random list Y has with probability at least 127/128 the following property: however ν s n^t copies are lost, a
subset S of the rest can be kept whose tiles have a union A that is closed (first clause: every W ⊆ A lies in a cheap
union of stars such that every other star meets W and that union in few members) and typical (second clause: every
pattern on at most q points has at least (1 - 1/q) times the expected number of extensions at every member of A and at
every t-subset off a small family M). -/
def H1 : Prop := ∀ t : ℕ, 2 ≤ t →
 let f n r := {U : Finset (Fin n) // #U = r}
 let N {n} q (M : Finset (Finset (Fin n))) := ∅ ∉ M ∧ ∀ U, q*#{x | x ∉ U ∧ insert x U ∈ M} ≤ n
 let R n {w} (U : Finset (Fin w)) (s ν c : ℝ) (G : Finset (Fin w ↪ Fin n) → Prop) :=
  let p := exp (-(s/(n.descFactorial w*(#U).choose t/n.choose t : ℕ)))
  c*∑ Y with ¬∀ V ⊆ Y, (∀ i ∈ V, ∀ j ∈ V, i ≠ j → #(univ.map i ∩ univ.map j) < t) →
   #(Y \ V) ≤ ν*s*n^t → ∃ S ⊆ V, G S, (1-p)^#Y*p^#Yᶜ ≤ 1
 ∀ q : ℕ, ∃ C, ∀ w (U : Finset (Fin w)), t ≤ #U → ∃ ν > 0, ∀ s > 0, s ≤ 1 → ∀ᶠ n in atTop, R n U s ν 128 fun S =>
  let A : Finset (f n t) := {e | ∃ i ∈ S, e.1 ⊆ U.map i}
  let a := 1-exp (-s)
  (∀ W ⊆ A, ∃ Z : Finset (Finset (Fin n)), (∀ z ∈ Z, #z < t) ∧ ∑ z ∈ Z, a*n^(t-#z) ≤ C*#W ∧
   let B : Finset (f n t) := {e | ∃ z ∈ Z, z ⊆ e.1}
   ∀ z, #z < t → (∀ e ∈ A, z ⊆ e.1 → e ∈ B) ∨ q*#{e ∈ A | z ⊆ e.1 ∧ e ∈ W ∪ B} ≤ a*n^(t-#z)) ∧
  ∃ M, N q M ∧ ∀ e : f n t, (e ∈ A ∨ ∀ S ∈ M, ¬S ⊆ e.1) →
   ∀ m ≤ q, ∀ (P : Finset (Finset (Fin m))) J (z : Fin m ↪ Fin n), J.map z = e.1 → (∀ E ∈ P, #E = t ∧ ¬E ⊆ J) →
   (1-1/q)*a^#P*n^(m-t) ≤ #{g : Fin m ↪ Fin n | (∀ i ∈ J, g i = z i) ∧ ∀ E ∈ P, ∃ e ∈ A, e.1 = E.map g}

open Finset Filter Classical Real in
/-- Pruning law, from the deletion law with the same t. For every q and every large admissible tile size h the surviving
tiles S can be chosen such that, for all but a fraction n^(-q) of the lists x (m ≥ (log n)/q random blocks through every
t-subset), there are a divisible V inside the union of the tiles, a set P ⊆ V of ports and a small family M with: after
any W ⊆ P is deleted from V such that the rest is divisible, blocks from the lists outside the sparse family F decompose
the rest up to a part D that is divisible on every tile; and every t-subset off V and off M lies in many blocks whose
other t-subsets are ports. -/
def H2 : Prop := ∀ k t : ℕ, 2 ≤ t → t < k →
let f n r := {U : Finset (Fin n) // #U = r}
let N {n} q (M : Finset (Finset (Fin n))) := ∅ ∉ M ∧ ∀ U, q*#{x | x ∉ U ∧ insert x U ∈ M} ≤ n
let R n {w} (U : Finset (Fin w)) (s ν c : ℝ) (G : Finset (Fin w ↪ Fin n) → Prop) :=
let p := exp (-(s/(n.descFactorial w*(#U).choose t/n.choose t : ℕ)))
c*∑ Y with ¬∀ V ⊆ Y, (∀ i ∈ V, ∀ j ∈ V, i ≠ j → #(univ.map i ∩ univ.map j) < t) →
#(Y \ V) ≤ ν*s*n^t → ∃ S ⊆ V, G S, (1-p)^#Y*p^#Yᶜ ≤ 1
(∀ q : ℕ, ∃ C, ∀ w (U : Finset (Fin w)), t ≤ #U → ∃ ν > 0, ∀ s > 0, s ≤ 1 → ∀ᶠ n in atTop, R n U s ν 128 fun S =>
let A : Finset (f n t) := {e | ∃ i ∈ S, e.1 ⊆ U.map i}
let a := 1-exp (-s)
(∀ W ⊆ A, ∃ Z : Finset (Finset (Fin n)), (∀ z ∈ Z, #z < t) ∧ ∑ z ∈ Z, a*n^(t-#z) ≤ C*#W ∧
let B : Finset (f n t) := {e | ∃ z ∈ Z, z ⊆ e.1}
∀ z, #z < t → (∀ e ∈ A, z ⊆ e.1 → e ∈ B) ∨ q*#{e ∈ A | z ⊆ e.1 ∧ e ∈ W ∪ B} ≤ a*n^(t-#z)) ∧
∃ M, N q M ∧ ∀ e : f n t, (e ∈ A ∨ ∀ S ∈ M, ¬S ⊆ e.1) →
∀ m ≤ q, ∀ P J, ∀ z : Fin m ↪ Fin n, J.map z = e.1 → (∀ E ∈ P, #E = t ∧ ¬E ⊆ J) →
(1-1/q)*a^#P*n^(m-t) ≤ #{g : Fin m ↪ Fin n | (∀ i ∈ J, g i = z i) ∧ ∀ E ∈ P, ∃ e ∈ A, e.1 = E.map g}) →
∀ q, ∀ᶠ h in atTop, (∀ i < t, (k-i).choose (t-i) ∣ (h-i).choose (t-i)) → ∀ w (U : Finset (Fin w)), #U = h →
∃ ν > 0, ∀ b > 0, ∃ s > 0, s ≤ b ∧ ∃ C, ∀ᶠ n in atTop,
let v (A : Finset (f n t)) := ∀ U, #U < t → (k-#U).choose (t-#U) ∣ #{e ∈ A | U ⊆ e.1}
∀ F : Finset (f n k), (∀ e : f n t, C*#{B ∈ F | e.1 ⊆ B.1} ≤ (n-t).choose (k-t)) → R n U s ν 64 fun S =>
∀ m, n ≤ 2^(q*m) → ∃ Z : Finset ((e : f n t) → Fin m → {B : f n k // e.1 ⊆ B.1}), n^q*#Z ≤ #Z+#Zᶜ ∧ ∀ x ∉ Z,
∃ V P : Finset (f n t), ∃ M, P ⊆ V ∧ v V ∧ N q M ∧ (∀ e ∈ V, ∃ i ∈ S, e.1 ⊆ U.map i) ∧
(∀ W ⊆ P, v (V \ W) → ∃ D ⊆ V \ W, (∀ i ∈ S, v {e ∈ D | e.1 ⊆ U.map i}) ∧
∃ Q : Finset (f n k), (∀ B ∈ Q, B ∉ F ∧ ∃ e i, (x e i).1 = B) ∧
∀ e : f n t, #{B ∈ Q | e.1 ⊆ B.1} = if e ∈ (V \ W) \ D then 1 else 0) ∧ ∀ e ∉ V, (∀ S ∈ M, ¬S ⊆ e.1) →
n^(k-t) ≤ C*#{B : f n k | B ∉ F ∧ e.1 ⊆ B.1 ∧ ∀ g : f n t, g.1 ⊆ B.1 → g = e ∨ g ∈ P}

open Finset Filter Classical Real in
/-- Reserve theorem, from the pruning law with the same k and t. In a dense down-closed family X the lists contain, for
all but a fraction n^(-q) of the lists, a sparse divisible reserve V with ports P ⊆ V: whatever divisible part of the
ports is used, the rest of the reserve is decomposed exactly by blocks from the lists outside F, and every other
t-subset of X off a small family lies in many blocks whose other t-subsets are ports. -/
def H3 : Prop := ∀ k t : ℕ, 2 ≤ t → t < k →
let f n r := {U : Finset (Fin n) // #U = r}
let N {n} q (M : Finset (Finset (Fin n))) := ∅ ∉ M ∧ ∀ U, q*#{x | x ∉ U ∧ insert x U ∈ M} ≤ n
let v {n} (A : Finset (f n t)) := ∀ U, #U < t → (k-#U).choose (t-#U) ∣ #{e ∈ A | U ⊆ e.1}
(∀ q, ∀ᶠ h in atTop, (∀ i < t, (k-i).choose (t-i) ∣ (h-i).choose (t-i)) → ∀ w (U : Finset (Fin w)), #U = h →
∃ ν > 0, ∀ b > 0, ∃ s > 0, s ≤ b ∧ ∃ C, ∀ᶠ n in atTop,
∀ F : Finset (f n k), (∀ e : f n t, C*#{B ∈ F | e.1 ⊆ B.1} ≤ (n-t).choose (k-t)) →
let p := exp (-(s/(n.descFactorial w*(#U).choose t/n.choose t : ℕ)))
64*∑ Y with ¬∀ V ⊆ Y, (∀ i ∈ V, ∀ j ∈ V, i ≠ j → #(univ.map i ∩ univ.map j) < t) →
#(Y \ V) ≤ ν*s*n^t → ∃ S ⊆ V, 
∀ m, n ≤ 2^(q*m) → ∃ Z : Finset ((e : f n t) → Fin m → {B : f n k // e.1 ⊆ B.1}), n^q*#Z ≤ #Z+#Zᶜ ∧ ∀ x ∉ Z,
∃ V P : Finset (f n t), ∃ M, P ⊆ V ∧ v V ∧ N q M ∧ (∀ e ∈ V, ∃ i ∈ S, e.1 ⊆ U.map i) ∧
(∀ W ⊆ P, v (V \ W) → ∃ D ⊆ V \ W, (∀ i ∈ S, v {e ∈ D | e.1 ⊆ U.map i}) ∧
∃ Q : Finset (f n k), (∀ B ∈ Q, B ∉ F ∧ ∃ e i, (x e i).1 = B) ∧
∀ e : f n t, #{B ∈ Q | e.1 ⊆ B.1} = if e ∈ (V \ W) \ D then 1 else 0) ∧ ∀ e ∉ V, (∀ S ∈ M, ¬S ⊆ e.1) →
n^(k-t) ≤ C*#{B : f n k | B ∉ F ∧ e.1 ⊆ B.1 ∧ ∀ g : f n t, g.1 ⊆ B.1 → g = e ∨ g ∈ P}, (1-p)^#Y*p^#Yᶜ ≤ 1) →
∀ q, ∃ C > 0, ∀ n ≥ C, ∀ X : Finset (Finset (Fin n)), ∅ ∈ X → (∀ U ∈ X, #U ≤ t ∧ ∀ V ⊆ U, V ∈ X) →
(∀ U ∈ X, #U < t → C*#{x | x ∈ U ∨ insert x U ∉ X} ≤ n) →
∀ F : Finset (f n k), (∀ e : f n t, C*#{B ∈ F | e.1 ⊆ B.1} ≤ (n-t).choose (k-t)) →
∀ m, n ≤ 2^(q*m) → ∃ Z : Finset ((e : f n t) → Fin m → {B : f n k // e.1 ⊆ B.1}), n^q*#Z ≤ #Z+#Zᶜ ∧ ∀ x ∉ Z,
∃ V P : Finset (f n t), ∃ M, P ⊆ V ∧ v V ∧ N q M ∧ (∀ e ∈ V, e.1 ∈ X) ∧ (∀ U : f n (t-1), q*#{e ∈ V | U.1 ⊆ e.1} ≤ n) ∧
(∀ W ⊆ P, v (V \ W) → ∃ Q : Finset (f n k), (∀ B ∈ Q, B ∉ F ∧ ∃ e i, (x e i).1 = B) ∧
∀ e : f n t, #{B ∈ Q | e.1 ⊆ B.1} = if e ∈ V \ W then 1 else 0) ∧ ∀ e ∉ V, e.1 ∈ X → (∀ S ∈ M, ¬S ⊆ e.1) →
n^(k-t) ≤ C*#{B : f n k | B ∉ F ∧ e.1 ⊆ B.1 ∧ ∀ g : f n t, g.1 ⊆ B.1 → g = e ∨ g ∈ P}

open Finset Filter Classical in
/-- Designs from the reserve theorem, by iterative absorption: if the divisibility conditions hold and n is large, some
family of k-subsets covers every t-subset exactly once. -/
def H4 : Prop := (∀ k t : ℕ, 2 ≤ t → t < k →
 let f n r := {U : Finset (Fin n) // #U = r}
 let v {n} (A : Finset (f n t)) := ∀ U, #U < t → (k-#U).choose (t-#U) ∣ #{e ∈ A | U ⊆ e.1}
 ∀ q, ∃ C > 0, ∀ n ≥ C, ∀ X : Finset (Finset (Fin n)), ∅ ∈ X → (∀ U ∈ X, #U ≤ t ∧ ∀ V ⊆ U, V ∈ X) →
 (∀ U ∈ X, #U < t → C*#{x | x ∈ U ∨ insert x U ∉ X} ≤ n) →
 ∀ F : Finset (f n k), (∀ e : f n t, C*#{B ∈ F | e.1 ⊆ B.1} ≤ (n-t).choose (k-t)) →
 ∀ m, n ≤ 2^(q*m) → ∃ Z : Finset ((e : f n t) → Fin m → {B : f n k // e.1 ⊆ B.1}), n^q*#Z ≤ #Z+#Zᶜ ∧ ∀ x ∉ Z,
 ∃ V P : Finset (f n t), ∃ M : Finset (Finset (Fin n)), P ⊆ V ∧ v V ∧ (∅ ∉ M ∧ ∀ U, q*#{x | x ∉ U ∧ insert x U ∈ M} ≤ n) ∧
 (∀ e ∈ V, e.1 ∈ X) ∧ (∀ U : f n (t-1), q*#{e ∈ V | U.1 ⊆ e.1} ≤ n) ∧
 (∀ W ⊆ P, v (V \ W) → ∃ Q : Finset (f n k), (∀ B ∈ Q, B ∉ F ∧ ∃ e i, (x e i).1 = B) ∧
 ∀ e : f n t, #{B ∈ Q | e.1 ⊆ B.1} = if e ∈ V \ W then 1 else 0) ∧ ∀ e ∉ V, e.1 ∈ X → (∀ S ∈ M, ¬S ⊆ e.1) →
 n^(k-t) ≤ C*#{B : f n k | B ∉ F ∧ e.1 ⊆ B.1 ∧ ∀ g : f n t, g.1 ⊆ B.1 → g = e ∨ g ∈ P}) →
 ∀ k t : ℕ, 1 ≤ t → t < k → ∀ᶠ n in atTop, (∀ i < t, (k-i).choose (t-i) ∣ (n-i).choose (t-i)) →
 ∃ P : Finset (Finset (Fin n)), (∀ B ∈ P, #B = k) ∧ ∀ S : Finset (Fin n), #S = t → ∃! B, B ∈ P ∧ S ⊆ B

theorem main : H1 → H2 → H3 → H4 → type_of% @SteinerSystems.infinitely_many_steiner_t5 := by
  intro h1 h2 h3 h4
  obtain ⟨N₀, hK⟩ := Filter.eventually_atTop.1
    (h4 (fun k t ht hk => h3 k t ht hk (h2 k t ht hk (h1 t ht))) 6 5 (by norm_num) (by norm_num))
  apply Set.Infinite.of_image (fun s : Σ k n : ℕ, SteinerSystems.SteinerSystem 5 k n => s.2.1)
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  have adm : ∀ i < 5, (6 - i).choose (5 - i) ∣ (720 * (N₀ + M + 1) + 6 - i).choose (5 - i) := fun i hi =>
    Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos (5 - i)) (by
      simp only [← Nat.descFactorial_eq_factorial_mul_choose]
      interval_cases i <;>
        exact Nat.dvd_of_mod_eq_zero (by simp [Nat.descFactorial, Nat.mul_mod, Nat.add_mod]))
  obtain ⟨P, uniform, cover⟩ := hK (720 * (N₀ + M + 1) + 6) (by omega) adm
  have hmem : 720 * (N₀ + M + 1) + 6 ∈ (fun s : Σ k n : ℕ, SteinerSystems.SteinerSystem 5 k n => s.2.1) ''
      {s | 5 < s.1 ∧ s.1 < s.2.1} :=
    ⟨⟨6, _, ⟨P, uniform, fun S hS => by
      obtain ⟨B, hB, only⟩ := cover S hS
      rw [Finset.card_eq_one]
      exact ⟨B, Finset.ext fun C => ⟨fun h => Finset.mem_singleton.mpr (only C (Finset.mem_filter.mp h)),
        fun h => Finset.mem_filter.mpr (Finset.mem_singleton.mp h ▸ hB)⟩⟩⟩⟩, ⟨by norm_num, by
      show 6 < 720 * (N₀ + M + 1) + 6
      omega⟩, rfl⟩
  have := hM hmem
  omega

end OMA.R_SteinerSystems_infinitely_many_steiner_t5_R2
