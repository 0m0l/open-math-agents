import OMAReductions.R_oeis_a231168_R1

open Nat

def Q (p : ℕ) : Bool := 1 < p && p < 6084 && Coprime p (min (p - 1) 77)!

theorem P {p} (h : Q p) : p.Prime := by
  simp [Q] at h
  rw [coprime_factorial_iff (by omega)] at h
  by_contra g
  have := minFac_sq_le_self (by omega) g
  obtain g | g : 78 ≤ p.minFac ∨ p ≤ p.minFac := by omega
  all_goals nlinarith

noncomputable def s (m : ℕ) : ℕ := Nat.rec 1024 (fun _ x => Nat.div (Nat.add x (Nat.div m x)) 2) 9

theorem OMA.solution : OMA.R_oeis_a231168_R1.H1 := by
  have h : ∀ c < 25, (List.range' (6 + 40 * c) 40).all fun n => (List.range' 1 780).any fun z => (fun y => (fun x => z + y < n && Q (6 * z - 1) && Q (6 * x + 1) && Q (6 * y - 1) && (fun m => s m * s m == m) (x ^ 2 + y ^ 2 + z ^ 2 + z)) (n - y - z)) (((List.range 160).filter fun y => Q (6 * y - 1)).getD (0x1d16173396e57ac6ec38e37c9d6d83fb608883f267deb9907a2b3c53e8484416f36d777f5250be819f7217792e012b2d18719b500c93991e7947fdbf6814dcb63c13c8fd12a325e1141331ef679eff1093749fd117d9f526d463f9588d98f3f5954f4a3372f2f9971b3670c0e3462172af08c4ea4253c2757426354a9c6e57c79de63e0fe19415f467bd013dea65468e1b02b6b6e91c560a615beed35133e7f87e5f2f7a0c4dd56e49dbffcc323101815297eb3682674ae34418fe2e4c99b79cf99e2f6a02e5375adc44d9432afe9be92c8de072136c32d3f1c674f39bd9911a8e03fbb4fdc319901fb9c91e8b44b2597b0935291763ea4af9d10a80fd77c48aeb553da870d5b381aaa3b5699daf2115c4f643ac5152e8eaaafdca2a4e2f7b43789bee228cc17547ed3d39a3f0c1a22a35640e7dbc5ae37c8a29bafc37e564ad1798dca131d09a11668085c65d61d77df6ad2b803fca78f62c2cdeb2db276fc41da61da5080b81c41ebcb57400b6c67e15acdce118079a5ecfd5ae3dc4d998cea427460f48e0dbd3bb9d57daccfd25b72c66b698538f3b51ede3b10de861617486822ade61eb91f168068fcd5bfe04688d3e89d846822e8e83797d467f8e56554b84cefe12c1cb19f389ec006070f67176eb44fba7b26e12daa74f555887a3801b9929dde3215579b2143bcdc4fbe9cf1aec78eb39016fade7c94dc992909803406abe3dcf4689035a45cf1d3a3ab7d04363dd3e01e0fa924e315fee4370fd1992365e6f9d4ff9dd9217688f5eaad2da97a2367c758b74e24d75f161a8f04ad68093d3da7cea3b62a8540c3295854f12c9326cc858a29ce4257525a9a555ea1aa6ce0e06ef837ccd6071e6e9110afb7823c1c813c77c8255acb8c24d6e1222fcc65bd91f62feaf4762a32b9ff0d7cc4bdf5305124d689fc6ee7f2f8c3ce100e553c100850a55fd465c0e6137cf441325d83c1d4caf09d82cc5e83a26063c02859c74eb074692f433c5a7e3a0a0c8402a54da4a8a6b4f71e20d38d34bdafd781a7a22fa0706b9fd15b5f8950eec5bab1fc8e8feb3c6dbababdc7a73745be4f1fda8c4ff778a792d997708a85ba4664ef80a6fef41ab7d92bc88e03c / 82 ^ (n - 6) % 82) 0) := by
    intro c _; interval_cases c <;> decide +kernel
  intro n a b
  obtain ⟨z, c, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 (h ((n - 6) / 40) (by omega)) n (by simp; omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.mem_range'_1] at h c
  generalize List.getD _ _ _ = y at h
  obtain ⟨⟨⟨⟨i, d⟩, e⟩, f⟩, g⟩ := h
  have := (P f).two_le
  exact ⟨n - y - z, y, z, by omega, by omega, by omega, by omega, ⟨_, g.symm⟩, P e, P f, P d⟩
