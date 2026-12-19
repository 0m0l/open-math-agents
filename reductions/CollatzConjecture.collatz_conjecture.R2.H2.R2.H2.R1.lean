-- Credit: @Bytes007
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2

/-!
Reduction CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R1 of step
CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.

Idea (2-adic refinement of the parity vector). For the standard Collatz map, the parities of
`n, T n, T^2 n, …` are fixed by `n mod 2^18` as long as at most 17 halvings have happened, since
`T^i (2^18 q + r) = a q + b` with `a = 3^o 2^(18-e)` even. So for every class `r mod 2^18` one
can follow the forced parity prefix and see whether it already reaches `27 m ≤ 44 e`.
The 19 classes mod 256 of the step lift to `19 * 1024 = 19456` classes mod `2^18`; the kernel
certifies `11961` of them inside `main` (each within `m ≤ 29` steps). Only the `7495` classes
that stay undetermined (38.5%) remain, packed into four `Nat.testBit` masks `H1..H4`, one per
group of base classes mod 256. Each `Hk` is the same statement as the step on fewer classes,
so it is still true if the Collatz conjecture is.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1

open CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 256 ∈ ([27, 31, 47, 63, 71] : List ℕ) →
    Nat.testBit 0x22102b8022a0a8b020b012a022b220202200b00020929820229231a022b228302210228022a0a120209011302212a2100290b2202292b820229231a022b2203022102b002280a9b020b013b022b2a2302290b2202292a820229021a022a0283020100b8022a0a9b020b013b022b2a23022902220228038202012118022b22831a022b2203022102b002280a9b020b013b022b2a2302290b2202292a820229021a022a0283020100b8022a0a9b020b013b022b2a23022902220228038202012118022b2283022102b8022a0a8b020b012a022b220202200b00020929820229231a022b228302210228022a0a120209011302212a2100290b2202292b8202292320226044254420052164404525704045246340456440604420560045015360416027604565446045216440452550404520434045405060402017004541536041602760456544604520444045007040402423004564506044205700454151604160254045644040440160004125304045246340456450604420450045414240414054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111011401c10100908c011591418110815c01150545810580950115910101100580010494c10114918d011591418110811401150509010480898110951080148591011495c10114918d0115910181108158011eaf1b8bbc9f698bbe8b0f8b9d89c38ba8aa7c09358fef8badaa9f0bbdbf9b8bbeab1b8bbc8b698ba89a0e0b1f99e38bbaab7e8b3d8fef8badaa9f0bbd9b8b8bba8f0a8b0c9c610bbe9b0f8b9f99e38bbaab3e8b3d8fab8bac8a0b0b98bd108a3e271b8bbc9f698bbe9b0f8b9f99a38bbaab5a8b3c8f4d8b8da8970bbdbf9b8bb (1024 * ([27, 31, 47, 63, 71] : List ℕ).idxOf (n % 256) + n % 262144 / 256) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 256 ∈ ([91, 103, 111, 127, 155] : List ℕ) →
    Nat.testBit 0x6040201700454153604160276045654460452044404500704040242300456450604420570045415160416025404564404044016000412530404524634045645060442045004541424041202260442544200521644045257040452463404564406044205600450153604160276045654460452164404525504045204340454057d5c5d6450585cc5e88451f138dc5de4fb4c5df4d87c5cfccd1c5dd55ad459e47a6c5c6d44b85dedfcdc5df578dc5de4fb4c5df4587c5cec4e1c5d4553e049ac7f7c5d6d54f85dedfcdc5df558dc5de45b4c5d44d07058fccf1c5dd55bf459ec7f7c5d6d54f85decdc5c5dd478545864e3085df4d87c5cfccf1c5dd559f459ec0494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111011401c10100908c011591418110815c01150545810580950115910101100580019a38bbaab5a8b3c8f4d8b8da8970bbdbf9b8bbeaf1b8bbc9f698bbe8b0f8b9d89c38ba8aa7c09358fef8badaa9f0bbdbf9b8bbeab1b8bbc8b698ba89a0e0b1f99e38bbaab7e8b3d8fef8badaa9f0bbd9b8b8bba8f0a8b0c9c610bbe9b0f8b9f99e38bbaab3e8b3d8fab8bac8a0b0b98bd108a3e271b8bbc9f698bbe9b0f8b9f9011401c10100908c011591418110815c01150545810580950115910101100580010494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111 (1024 * ([91, 103, 111, 127, 155] : List ℕ).idxOf (n % 256) + n % 262144 / 256) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

def H3 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 256 ∈ ([159, 167, 191, 207, 223] : List ℕ) →
    Nat.testBit 0x21a022a0283020100b8022a0a9b020b013b022b2a23022902220228038202012118022b2283022102b8022a0a8b020b012a022b220202200b00020929820229231a022b228302210228022a0a120209011302212a2100290b2202292b820229231a022b2203022102b002280a9b020b013b022b2a2302290b2202292a820229416027604565446045216440452550404520434045405060402017004541536041602760456544604520444045007040402423004564506044205700454151604160254045644040440160004125304045246340456450604420450045414240412022604425442005216440452570404524634045644060442056004501536062f44228f89c6e2ef27da62efa6c3e2e7e668e2eeaad6a2cf23d362e36a25c2ef6fe6e2efabc6e2ef27da62efa2c3e2e76270e2ea2a9f024d63fbe2eb6aa7c2ef6fe6e2efaac6e2ef22da62ea268382c7e678e2eeaadfa2cf63fbe2eb6aa7c2ef66e2e2eea3c2a2c3271842efa6c3e2e7e678e2eeaacfa2cf63eae2eb2282c2e00805c0115054d8105809d8115951181148111011401c10100908c011591418110815c01150545810580950115910101100580010494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d01150141813177d361f173f3347177556b516791e9b171b512e177b7f37177d5e3717793ed3177d161f173b1387175154f8126b1fdf175b553e177b7f37177d5637177916d31751341c163f33c7177556fd167b1fdf175b553e177b371717751e15161938c2177d361f173f33c71775567d167b1f571759141617317a21147c4e3717793ed (1024 * ([159, 167, 191, 207, 223] : List ℕ).idxOf (n % 256) + n % 262144 / 256) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

def H4 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 256 ∈ ([231, 239, 251, 255] : List ℕ) →
    Nat.testBit 0xffeffefeffffdafeffeefbeeffdefafefeceeeb6ffcfdbcaeba4fffeffcffedaffeffefeffffdafeffeefbeeffcefadafadccfb6ffdffbfefbecfffeffcffedaffeefefeffdedafefacceb82dd5efafefedeefb6ffdffbfefbecfffeffcefadafecfeaa6fbf992feffeefbeeffdefafefedeefb6ffdffafefbecfaeefecfce9080010494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111011401c10100908c011591418110815c011505458105809501159101011005df175b553e177b371717751e15161938c2177d361f173f33c71775567d167b1f571759141617317a21147c4e3717793ed3177d361f173f3347177556b516791e9b171b512e177b7f37177d5e3717793ed3177d161f173b1387175154f8126b1fdf175b553e177b7f37177d5637177916d31751341c163f33c7177556fd167b1f0456544604521644045255040452043404540506040201700454153604160276045654460452044404500704040242300456450604420570045415160416025404564404044016000412530404524634045645060442045004541424041202260442544200521644045257040452463404564406044205600450153604160276 (1024 * ([231, 239, 251, 255] : List ℕ).idxOf (n % 256) + n % 262144 / 256) = true →
    n % 3 ≠ 2 →
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card

section Helpers

private lemma collatzStep_aff {a b q : ℕ} (ha : a % 2 = 0) :
    collatzStep (a * q + b) =
      (if b % 2 = 0 then a / 2 else 3 * a) * q + (if b % 2 = 0 then b / 2 else 3 * b + 1) := by
  have ha2 : a = 2 * (a / 2) := by omega
  have haq : a * q = 2 * ((a / 2) * q) := by
    calc a * q = (2 * (a / 2)) * q := by rw [← ha2]
      _ = 2 * ((a / 2) * q) := by ring
  unfold collatzStep
  by_cases hb : b % 2 = 0
  · have hev : Even (a * q + b) := by
      rw [Nat.even_iff, haq]; omega
    rw [if_pos hev, if_pos hb, if_pos hb, haq]
    omega
  · have hnev : ¬ Even (a * q + b) := by
      rw [Nat.even_iff, haq]; omega
    rw [if_neg hnev, if_neg hb, if_neg hb]
    ring

private lemma evens_succ (n m : ℕ) :
    ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card =
      ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card +
        (if collatzStep^[m] n % 2 = 0 then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- Follow the forced parity prefix of the class `a q + b` (`a` even), counting halvings. -/
private def walk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, a, b, e, m =>
    if a % 2 = 1 then false
    else if 27 * (m + 1) ≤ 44 * (e + if b % 2 = 0 then 1 else 0) then true
    else walk f (if b % 2 = 0 then a / 2 else 3 * a) (if b % 2 = 0 then b / 2 else 3 * b + 1)
      (e + if b % 2 = 0 then 1 else 0) (m + 1)

private lemma walk_sound (n q : ℕ) : ∀ f a b e m, walk f a b e m = true →
    collatzStep^[m] n = a * q + b →
    ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card = e →
    ∃ m' : ℕ, 1 ≤ m' ∧
      27 * m' ≤ 44 * ((Finset.range m').filter (fun i => collatzStep^[i] n % 2 = 0)).card
  | 0, _, _, _, _, h, _, _ => by simp [walk] at h
  | f + 1, a, b, e, m, h, hit, hev => by
    have ha : a % 2 = 0 := by
      by_contra hc
      have : a % 2 = 1 := by omega
      simp [walk, this] at h
    have hpar : collatzStep^[m] n % 2 = b % 2 := by
      rw [hit]
      have ha2 : a = 2 * (a / 2) := by omega
      have haq : a * q = 2 * ((a / 2) * q) := by
        calc a * q = (2 * (a / 2)) * q := by rw [← ha2]
          _ = 2 * ((a / 2) * q) := by ring
      rw [haq]; omega
    have hev' : ((Finset.range (m + 1)).filter (fun i => collatzStep^[i] n % 2 = 0)).card =
        e + if b % 2 = 0 then 1 else 0 := by
      rw [evens_succ, hev, hpar]
    have ha1 : ¬ a % 2 = 1 := by omega
    simp only [walk, ha1, if_false] at h
    by_cases hc : 27 * (m + 1) ≤ 44 * (e + if b % 2 = 0 then 1 else 0)
    · exact ⟨m + 1, by omega, by rw [hev']; exact hc⟩
    · rw [if_neg hc] at h
      refine walk_sound n q f _ _ _ (m + 1) h ?_ hev'
      rw [Function.iterate_succ_apply', hit, collatzStep_aff ha]

private def certOk (r : ℕ) : Bool := walk 40 262144 r 0 0

private lemma certOk_sound {n : ℕ} (h : certOk (n % 262144) = true) :
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
  refine walk_sound n (n / 262144) 40 262144 (n % 262144) 0 0 h ?_ (by simp)
  simp only [Function.iterate_zero, id_eq]
  omega

private def B1 : List ℕ := [27, 31, 47, 63, 71]
private def m1 : ℕ := 0x22102b8022a0a8b020b012a022b220202200b00020929820229231a022b228302210228022a0a120209011302212a2100290b2202292b820229231a022b2203022102b002280a9b020b013b022b2a2302290b2202292a820229021a022a0283020100b8022a0a9b020b013b022b2a23022902220228038202012118022b22831a022b2203022102b002280a9b020b013b022b2a2302290b2202292a820229021a022a0283020100b8022a0a9b020b013b022b2a23022902220228038202012118022b2283022102b8022a0a8b020b012a022b220202200b00020929820229231a022b228302210228022a0a120209011302212a2100290b2202292b8202292320226044254420052164404525704045246340456440604420560045015360416027604565446045216440452550404520434045405060402017004541536041602760456544604520444045007040402423004564506044205700454151604160254045644040440160004125304045246340456450604420450045414240414054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111011401c10100908c011591418110815c01150545810580950115910101100580010494c10114918d011591418110811401150509010480898110951080148591011495c10114918d0115910181108158011eaf1b8bbc9f698bbe8b0f8b9d89c38ba8aa7c09358fef8badaa9f0bbdbf9b8bbeab1b8bbc8b698ba89a0e0b1f99e38bbaab7e8b3d8fef8badaa9f0bbd9b8b8bba8f0a8b0c9c610bbe9b0f8b9f99e38bbaab3e8b3d8fab8bac8a0b0b98bd108a3e271b8bbc9f698bbe9b0f8b9f99a38bbaab5a8b3c8f4d8b8da8970bbdbf9b8bb

private def B2 : List ℕ := [91, 103, 111, 127, 155]
private def m2 : ℕ := 0x6040201700454153604160276045654460452044404500704040242300456450604420570045415160416025404564404044016000412530404524634045645060442045004541424041202260442544200521644045257040452463404564406044205600450153604160276045654460452164404525504045204340454057d5c5d6450585cc5e88451f138dc5de4fb4c5df4d87c5cfccd1c5dd55ad459e47a6c5c6d44b85dedfcdc5df578dc5de4fb4c5df4587c5cec4e1c5d4553e049ac7f7c5d6d54f85dedfcdc5df558dc5de45b4c5d44d07058fccf1c5dd55bf459ec7f7c5d6d54f85decdc5c5dd478545864e3085df4d87c5cfccf1c5dd559f459ec0494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111011401c10100908c011591418110815c01150545810580950115910101100580019a38bbaab5a8b3c8f4d8b8da8970bbdbf9b8bbeaf1b8bbc9f698bbe8b0f8b9d89c38ba8aa7c09358fef8badaa9f0bbdbf9b8bbeab1b8bbc8b698ba89a0e0b1f99e38bbaab7e8b3d8fef8badaa9f0bbd9b8b8bba8f0a8b0c9c610bbe9b0f8b9f99e38bbaab3e8b3d8fab8bac8a0b0b98bd108a3e271b8bbc9f698bbe9b0f8b9f9011401c10100908c011591418110815c01150545810580950115910101100580010494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111

private def B3 : List ℕ := [159, 167, 191, 207, 223]
private def m3 : ℕ := 0x21a022a0283020100b8022a0a9b020b013b022b2a23022902220228038202012118022b2283022102b8022a0a8b020b012a022b220202200b00020929820229231a022b228302210228022a0a120209011302212a2100290b2202292b820229231a022b2203022102b002280a9b020b013b022b2a2302290b2202292a820229416027604565446045216440452550404520434045405060402017004541536041602760456544604520444045007040402423004564506044205700454151604160254045644040440160004125304045246340456450604420450045414240412022604425442005216440452570404524634045644060442056004501536062f44228f89c6e2ef27da62efa6c3e2e7e668e2eeaad6a2cf23d362e36a25c2ef6fe6e2efabc6e2ef27da62efa2c3e2e76270e2ea2a9f024d63fbe2eb6aa7c2ef6fe6e2efaac6e2ef22da62ea268382c7e678e2eeaadfa2cf63fbe2eb6aa7c2ef66e2e2eea3c2a2c3271842efa6c3e2e7e678e2eeaacfa2cf63eae2eb2282c2e00805c0115054d8105809d8115951181148111011401c10100908c011591418110815c01150545810580950115910101100580010494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d01150141813177d361f173f3347177556b516791e9b171b512e177b7f37177d5e3717793ed3177d161f173b1387175154f8126b1fdf175b553e177b7f37177d5637177916d31751341c163f33c7177556fd167b1fdf175b553e177b371717751e15161938c2177d361f173f33c71775567d167b1f571759141617317a21147c4e3717793ed

private def B4 : List ℕ := [231, 239, 251, 255]
private def m4 : ℕ := 0xffeffefeffffdafeffeefbeeffdefafefeceeeb6ffcfdbcaeba4fffeffcffedaffeffefeffffdafeffeefbeeffcefadafadccfb6ffdffbfefbecfffeffcffedaffeefefeffdedafefacceb82dd5efafefedeefb6ffdffbfefbecfffeffcefadafecfeaa6fbf992feffeefbeeffdefafefedeefb6ffdffafefbecfaeefecfce9080010494c10114918d011591418110811401150509010480898110951080148591011495c10114918d01159101811081580114054d8105809d8115951181148591011495410114810d011501418100805c0115054d8105809d8115951181148111011401c10100908c011591418110815c011505458105809501159101011005df175b553e177b371717751e15161938c2177d361f173f33c71775567d167b1f571759141617317a21147c4e3717793ed3177d361f173f3347177556b516791e9b171b512e177b7f37177d5e3717793ed3177d161f173b1387175154f8126b1fdf175b553e177b7f37177d5637177916d31751341c163f33c7177556fd167b1f0456544604521644045255040452043404540506040201700454153604160276045654460452044404500704040242300456450604420570045415160416025404564404044016000412530404524634045645060442045004541424041202260442544200521644045257040452463404564406044205600450153604160276

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private lemma cover_1 : B1.all (fun s => (List.range 1024).all (fun j =>
    Nat.testBit m1 (1024 * B1.idxOf s + j) || certOk (s + 256 * j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private lemma cover_2 : B2.all (fun s => (List.range 1024).all (fun j =>
    Nat.testBit m2 (1024 * B2.idxOf s + j) || certOk (s + 256 * j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private lemma cover_3 : B3.all (fun s => (List.range 1024).all (fun j =>
    Nat.testBit m3 (1024 * B3.idxOf s + j) || certOk (s + 256 * j))) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private lemma cover_4 : B4.all (fun s => (List.range 1024).all (fun j =>
    Nat.testBit m4 (1024 * B4.idxOf s + j) || certOk (s + 256 * j))) = true := by
  decide +kernel

private lemma base_split {n : ℕ}
    (h : n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ)) :
    n % 256 ∈ B1 ∨ n % 256 ∈ B2 ∨ n % 256 ∈ B3 ∨ n % 256 ∈ B4 := by
  simp only [B1, B2, B3, B4, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  omega

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2.H2 := by
  intro hyp1 hyp2 hyp3 hyp4 n hn hL hmod3
  have hj : n % 262144 / 256 ∈ List.range 1024 := by
    rw [List.mem_range]
    have : n % 262144 < 262144 := Nat.mod_lt _ (by decide)
    omega
  have hdecomp : n % 256 + 256 * (n % 262144 / 256) = n % 262144 := by omega
  have k1 : n % 256 ∈ B1 → ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
    intro hs
    have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_1 (n % 256) hs)
      (n % 262144 / 256) hj
    rw [hdecomp] at hc
    rcases Bool.or_eq_true_iff.mp hc with hm | hcert
    · exact hyp1 n hn hs hm hmod3
    · exact certOk_sound hcert
  have k2 : n % 256 ∈ B2 → ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
    intro hs
    have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_2 (n % 256) hs)
      (n % 262144 / 256) hj
    rw [hdecomp] at hc
    rcases Bool.or_eq_true_iff.mp hc with hm | hcert
    · exact hyp2 n hn hs hm hmod3
    · exact certOk_sound hcert
  have k3 : n % 256 ∈ B3 → ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
    intro hs
    have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_3 (n % 256) hs)
      (n % 262144 / 256) hj
    rw [hdecomp] at hc
    rcases Bool.or_eq_true_iff.mp hc with hm | hcert
    · exact hyp3 n hn hs hm hmod3
    · exact certOk_sound hcert
  have k4 : n % 256 ∈ B4 → ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
    intro hs
    have hc := List.all_eq_true.mp (List.all_eq_true.mp cover_4 (n % 256) hs)
      (n % 262144 / 256) hj
    rw [hdecomp] at hc
    rcases Bool.or_eq_true_iff.mp hc with hm | hcert
    · exact hyp4 n hn hs hm hmod3
    · exact certOk_sound hcert
  rcases base_split hL with h | h | h | h
  · exact k1 h
  · exact k2 h
  · exact k3 h
  · exact k4 h

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1
