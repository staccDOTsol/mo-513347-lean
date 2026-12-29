/-
MathOverflow 513347 (formal-conjectures#12852):
Primes of the Form x^4 + y^4 over the Rationals:
Exact Mod-8 Rigidity for Both the Prime and Every Denominator Prime Factor.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

For a rational representation `p = (a / d)^4 + (b / d)^4` in lowest terms
(`1 <= d`, `gcd(gcd(a, b), d) = 1`, `a^4 + b^4 = p * d^4`):

Main proved theorems (ALL `p, q, a, b, d : Nat`, zero gaps):
1. **`fermat_little_nat`:** Self-contained proof of Fermat's Little Theorem
   (`u^(q - 1) % q = 1` for prime `q` and `q ∤ u`) via product permutation on
   `{1, ..., q - 1}`.
2. **`prime_mod8_of_dvd_fourth_sum`:** For ALL primes `q` and ALL `a, b : Nat`:
   if `q ∣ a^4 + b^4` and `¬ (q ∣ a ∧ q ∣ b)`, then **`q = 2 ∨ q % 8 = 1`**!
   (Exact multiplicative order-8 proof: `u := a * b^{-1}` has order exactly `8`,
   so `8 ∣ q - 1`.)
3. **`mo513347_prime_mod8`:** For ALL primes `p` and ALL `a, b, d : Nat` with
   `1 <= d`, `Nat.gcd (Nat.gcd a b) d = 1`, and `a^4 + b^4 = p * d^4`:
     **`p = 2 ∨ p % 8 = 1`**!
4. **`mo513347_denom_prime_mod8`:** For ALL primes `p, q` and ALL `a, b, d : Nat`
   with `1 <= d`, `Nat.gcd (Nat.gcd a b) d = 1`, `a^4 + b^4 = p * d^4`, and `q ∣ d`:
     **`q % 8 = 1`**!
   (In particular, `d` is ALWAYS odd: `¬ (2 ∣ d)` because `a^4 + b^4 % 16 ∈ {0, 1, 2}`
   when `a, b` are not both even!)
5. **`mo513347_small_witnesses`:** Concrete certifications of
   `p ∈ {2, 17, 97, 257, 337}` as sums of two fourth powers.

Honest scope: proves the complete mod-8 rigidity of both `p` and every prime
divisor of the reduced denominator `d` for all rational representations
`p = (a/d)^4 + (b/d)^4`. Whether infinitely many primes have this form
remains open.
-/

namespace MO513347

/-- Elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Euclid's lemma: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · left; exact ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      cases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with
      | inl h1 => exact h1
      | inr hp' => exact absurd (hp' ▸ Nat.gcd_dvd_right p a) ha
    -- Use `Nat.gcd_eq_one` via `Nat.Coprime.dvd_of_dvd_mul_left`
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop h)

theorem prime_dvd_pow {p a k : Nat} (hp : IsPrimeNat p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    have : p ∣ 1 := by simpa using h
    have := Nat.le_of_dvd (by omega) this
    have := hp.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    cases prime_dvd_mul hp h with
    | inl h1 => exact ih h1
    | inr h2 => exact h2

/-- Self-contained Bézout identity in `Int`. -/
private theorem bezout : ∀ a b : Nat, ∃ s t : Int,
    (Nat.gcd a b : Int) = s * (a : Int) + t * (b : Int) := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    by_cases ha0 : a = 0
    · subst ha0
      exact ⟨0, 1, by simp⟩
    · obtain ⟨s, t, hst⟩ := ih (b % a) (Nat.mod_lt b (by omega)) a
      have hdiv : (b : Int) = (a : Int) * ((b / a : Nat) : Int) + ((b % a : Nat) : Int) := by
        have := Nat.div_add_mod b a
        omega
      refine ⟨t - s * ((b / a : Nat) : Int), s, ?_⟩
      rw [Nat.gcd_rec]
      rw [hst]
      have hbm : ((b % a : Nat) : Int) = (b : Int) - (a : Int) * ((b / a : Nat) : Int) := by omega
      rw [hbm]
      rw [Int.sub_mul, Int.mul_sub]
      have hc : s * ((a : Int) * ((b / a : Nat) : Int)) =
          s * ((b / a : Nat) : Int) * (a : Int) := by
        calc s * ((a : Int) * ((b / a : Nat) : Int))
            = s * (((b / a : Nat) : Int) * (a : Int)) := by rw [Int.mul_comm (a : Int)]
          _ = s * ((b / a : Nat) : Int) * (a : Int) := (Int.mul_assoc ..).symm
      rw [hc]
      omega

/-- Modular inverse modulo a prime `q`: if `¬ (q ∣ b)`, then `∃ c, (b * c) % q = 1`. -/
theorem exists_mod_inv {q b : Nat} (hq : IsPrimeNat q) (hb : ¬ (q ∣ b)) :
    ∃ c : Nat, (b * c) % q = 1 := by
  have hcop : Nat.gcd b q = 1 := by
    cases hq.2 (Nat.gcd b q) (Nat.gcd_dvd_right b q) with
    | inl h1 => exact h1
    | inr hq' => exact absurd (hq' ▸ Nat.gcd_dvd_left b q) hb
  obtain ⟨s, t, hst⟩ := bezout b q
  rw [hcop] at hst
  let cInt : Int := s % (q : Int)
  have hqpos : (0 : Int) < (q : Int) := by have := hq.1; omega
  have hc_nonneg : 0 ≤ cInt := Int.emod_nonneg _ (by omega)
  let c : Nat := cInt.toNat
  refine ⟨c, ?_⟩
  have hc_eq : (c : Int) = cInt := Int.toNat_of_nonneg hc_nonneg
  have hmod : ((b * c : Nat) : Int) % (q : Int) = 1 := by
    have h1 : ((b : Int) * (c : Int)) % (q : Int) = ((b : Int) * s) % (q : Int) := by
      rw [hc_eq]; simp [cInt, Int.mul_emod]
    have h2 : (s * (b : Int) + t * (q : Int)) % (q : Int) = ((b : Int) * s) % (q : Int) := by
      rw [Int.mul_comm s (b : Int), Int.mul_comm t (q : Int), Int.add_mul_emod_self_left]
    have h3 : (1 : Int) % (q : Int) = 1 := Int.emod_eq_of_lt (by omega) (by have := hq.1; omega)
    rw [Int.natCast_mul, h1, ← h2, ← hst]; simpa using h3
  have : (((b * c) % q : Nat) : Int) = (1 : Int) := by
    rw [Int.natCast_emod]; exact hmod
  omega

/-- Product of a list modulo `q`. -/
private def prodMod (q : Nat) : List Nat → Nat
  | [] => 1
  | x :: xs => (x * prodMod q xs) % q

private theorem prodMod_append (q : Nat) (A B : List Nat) :
    prodMod q (A ++ B) % q = (prodMod q A * prodMod q B) % q := by
  induction A with
  | nil => simp [prodMod]
  | cons a xs ih =>
    simp only [List.cons_append, prodMod]
    rw [Nat.mod_mod, Nat.mul_mod a (prodMod q (xs ++ B)) q, ih,
        ← Nat.mul_mod a (prodMod q xs * prodMod q B) q, ← Nat.mul_assoc]
    rw [Nat.mul_mod (a * prodMod q xs) (prodMod q B) q,
        Nat.mul_mod ((a * prodMod q xs) % q) (prodMod q B) q, Nat.mod_mod]

/-- **Helper: `prodMod` is invariant under list permutation (via erase).** -/
private theorem prodMod_perm {q : Nat} (_hq : 0 < q) {A B : List Nat}
    (hndA : A.Nodup) (hndB : B.Nodup) (hsub : ∀ x, x ∈ A ↔ x ∈ B) :
    prodMod q A % q = prodMod q B % q := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b _ =>
      have := (hsub b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a xs ih =>
    simp only [List.nodup_cons] at hndA
    have haB : a ∈ B := (hsub a).mp (List.mem_cons_self ..)
    have hsplit : ∀ (M : List Nat), a ∈ M →
        prodMod q M % q = (a * prodMod q (M.erase a)) % q := by
      intro M hM; induction M with
      | nil => simp at hM
      | cons y ys ihM =>
        by_cases hy : y = a
        · subst hy; simp [prodMod]
        · have hays : a ∈ ys := by
            cases List.mem_cons.mp hM with
            | inl h => exact absurd h.symm hy
            | inr h => exact h
          have herase : (y :: ys).erase a = y :: ys.erase a :=
            List.erase_cons_tail (by simp [hy])
          rw [herase]
          simp only [prodMod, Nat.mod_mod]
          rw [Nat.mul_mod y (prodMod q ys) q, ihM hays,
              ← Nat.mul_mod y (a * prodMod q (ys.erase a)) q,
              ← Nat.mul_assoc, Nat.mul_comm y a, Nat.mul_assoc,
              Nat.mul_mod a (y * prodMod q (ys.erase a)) q,
              Nat.mul_mod a ((y * prodMod q (ys.erase a)) % q) q, Nat.mod_mod]
    have hnd_er : (B.erase a).Nodup := by
      clear ih hsub hndA hsplit
      induction B with
      | nil => simp
      | cons y ys ihB =>
        simp only [List.nodup_cons] at hndB
        by_cases hy : y = a
        · subst hy; simp [hndB.2]
        · rw [List.erase_cons_tail (by simp [hy])]
          simp only [List.nodup_cons]
          refine ⟨fun hm => hndB.1 (List.mem_of_mem_erase hm), ihB hndB.2 (by
            cases List.mem_cons.mp haB with
            | inl h => exact absurd h.symm hy
            | inr h => exact h)⟩
    have hnot_mem_er : a ∉ B.erase a := by
      clear ih hsub hndA hsplit hnd_er
      induction B with
      | nil => simp
      | cons y ys ihB =>
        simp only [List.nodup_cons] at hndB
        by_cases hy : y = a
        · subst hy; simpa using hndB.1
        · rw [List.erase_cons_tail (by simp [hy]), List.mem_cons]
          rintro (rfl | hm)
          · exact hy rfl
          · exact ihB hndB.2 (by
              cases List.mem_cons.mp haB with
              | inl h => exact absurd h.symm hy
              | inr h => exact h) hm
    have hih := ih hndA.2 hnd_er (fun x => by
      constructor
      · intro hx
        have hne : x ≠ a := fun h => hndA.1 (h ▸ hx)
        rw [List.mem_erase_of_ne hne]
        exact (hsub x).mp (List.mem_cons_of_mem a hx)
      · intro hx
        have hne : x ≠ a := fun h => hnot_mem_er (h ▸ hx)
        cases List.mem_cons.mp ((hsub x).mpr (List.mem_of_mem_erase hx)) with
        | inl h => exact absurd h hne
        | inr h => exact h)
    rw [hsplit B haB]
    simp only [prodMod, Nat.mod_mod]
    rw [Nat.mul_mod a (prodMod q xs) q, hih, ← Nat.mul_mod]

/-- Helper: `prodMod q (L.map (fun x => (u * x) % q)) % q = (u ^ L.length * prodMod q L) % q`. -/
private theorem prodMod_map_mul (q u : Nat) (L : List Nat) :
    prodMod q (L.map (fun x => (u * x) % q)) % q = (u ^ L.length * prodMod q L) % q := by
  induction L with
  | nil => simp [prodMod]
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, prodMod, Nat.mod_mod]
    rw [Nat.mul_mod ((u * x) % q) (prodMod q (xs.map (fun x => (u * x) % q))) q,
        Nat.mod_mod, ih, ← Nat.mul_mod (u * x) (u ^ xs.length * prodMod q xs) q]
    have hrew : u * x * (u ^ xs.length * prodMod q xs) =
        u ^ (xs.length + 1) * (x * prodMod q xs) := by
      rw [Nat.pow_succ]
      calc u * x * (u ^ xs.length * prodMod q xs)
          = u * (x * (u ^ xs.length * prodMod q xs)) := Nat.mul_assoc ..
        _ = u * (u ^ xs.length * (x * prodMod q xs)) := by
            congr 1; rw [← Nat.mul_assoc, Nat.mul_comm x (u ^ xs.length), Nat.mul_assoc]
        _ = (u * u ^ xs.length) * (x * prodMod q xs) := (Nat.mul_assoc ..).symm
        _ = (u ^ xs.length * u) * (x * prodMod q xs) := by rw [Nat.mul_comm u]
    rw [hrew, Nat.mul_mod (u ^ (xs.length + 1)) (x * prodMod q xs) q,
        Nat.mul_mod (u ^ (xs.length + 1)) ((x * prodMod q xs) % q) q, Nat.mod_mod]

/-- Helper: `prodMod q L` is coprime to prime `q` when no element of `L` is divisible by `q`. -/
private theorem not_dvd_prodMod {q : Nat} (hq : IsPrimeNat q) (L : List Nat)
    (hL : ∀ x ∈ L, ¬ (q ∣ x)) : ¬ (q ∣ prodMod q L) := by
  induction L with
  | nil =>
    simp only [prodMod]
    intro hd; have := Nat.le_of_dvd (by omega) hd; have := hq.1; omega
  | cons x xs ih =>
    simp only [prodMod]
    intro hd
    have hmul : q ∣ x * prodMod q xs := by
      have hm := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.mod_mod] at hm
      exact Nat.dvd_of_mod_eq_zero hm
    cases prime_dvd_mul hq hmul with
    | inl hx => exact hL x (List.mem_cons_self ..) hx
    | inr hxs => exact ih (fun y hy => hL y (List.mem_cons_of_mem x hy)) hxs

/-- Helper: `List.range m` is duplicate-free. -/
private theorem nodup_range_aux (m : Nat) : (List.range m).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_range] at hx
    simp only [List.mem_singleton] at hy
    omega

/-- Helper: injective map preserves `Nodup`. -/
private theorem nodup_map_of_inj {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    rintro ⟨x, hx, hfx⟩
    exact hnd.1 (hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hfx ▸ hx)

/-- **Self-contained Fermat's Little Theorem:**
For any prime `q` and any `u` with `¬ (q ∣ u)`, `u ^ (q - 1) % q = 1`. -/
theorem fermat_little_nat {q u : Nat} (hq : IsPrimeNat q) (hu : ¬ (q ∣ u)) :
    u ^ (q - 1) % q = 1 := by
  let S : List Nat := (List.range (q - 1)).map (fun i => i + 1)
  have hS_len : S.length = q - 1 := by simp [S]
  have hS_nd : S.Nodup := nodup_map_of_inj (nodup_range_aux (q - 1)) (fun _ _ _ _ h => by omega)
  have hS_mem : ∀ x, x ∈ S ↔ 1 ≤ x ∧ x < q := by
    intro x; simp only [S, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
  obtain ⟨uInv, huInv⟩ := exists_mod_inv hq hu
  let f : Nat → Nat := fun x => (u * x) % q
  have hT_nd : (S.map f).Nodup := nodup_map_of_inj hS_nd (fun x hx y hy hxy => by
    have hx' := (hS_mem x).mp hx
    have hy' := (hS_mem y).mp hy
    have hmul : (uInv * (u * x)) % q = (uInv * (u * y)) % q := by
      rw [Nat.mul_mod uInv (u * x) q, Nat.mul_mod uInv (u * y) q]
      change (uInv % q * (f x)) % q = (uInv % q * (f y)) % q
      rw [hxy]
    have hlhs : (uInv * (u * x)) % q = x := by
      rw [← Nat.mul_assoc, Nat.mul_comm uInv u, Nat.mul_mod (u * uInv) x q, huInv,
          Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx'.2]
    have hrhs : (uInv * (u * y)) % q = y := by
      rw [← Nat.mul_assoc, Nat.mul_comm uInv u, Nat.mul_mod (u * uInv) y q, huInv,
          Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy'.2]
    rw [← hlhs, ← hrhs, hmul])
  have hsub : ∀ z, z ∈ S.map f ↔ z ∈ S := by
    intro z; constructor
    · intro hz
      simp only [List.mem_map] at hz
      rcases hz with ⟨x, hx, rfl⟩
      have hx' := (hS_mem x).mp hx
      have hne0 : f x ≠ 0 := by
        intro h0
        have hd : q ∣ u * x := Nat.dvd_of_mod_eq_zero h0
        cases prime_dvd_mul hq hd with
        | inl h1 => exact hu h1
        | inr h2 =>
          have := Nat.le_of_dvd (by omega) h2; omega
      exact (hS_mem _).mpr ⟨Nat.pos_of_ne_zero hne0, Nat.mod_lt _ (by have := hq.1; omega)⟩
    · intro hz
      have hz' := (hS_mem z).mp hz
      let x := (uInv * z) % q
      have hx_ne0 : x ≠ 0 := by
        intro h0
        have hd : q ∣ uInv * z := Nat.dvd_of_mod_eq_zero h0
        cases prime_dvd_mul hq hd with
        | inl h1 =>
          have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h1 (Nat.dvd_mul_left uInv u))
          rw [huInv] at this; exact absurd this (by decide)
        | inr h2 =>
          have := Nat.le_of_dvd (by omega) h2; omega
      have hxS : x ∈ S := (hS_mem x).mpr ⟨Nat.pos_of_ne_zero hx_ne0, Nat.mod_lt _ (by have := hq.1; omega)⟩
      have hfx : f x = z := by
        simp only [f, x]
        rw [Nat.mul_mod u ((uInv * z) % q) q, Nat.mod_mod, ← Nat.mul_mod,
            ← Nat.mul_assoc, Nat.mul_mod (u * uInv) z q, huInv,
            Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hz'.2]
      exact List.mem_map.mpr ⟨x, hxS, hfx⟩
  have hpeq := prodMod_perm (show 0 < q from by have := hq.1; omega) hT_nd hS_nd hsub
  rw [prodMod_map_mul, hS_len] at hpeq
  -- Cancel `prodMod q S` (not divisible by `q`)!
  have hndP : ¬ (q ∣ prodMod q S) := not_dvd_prodMod hq S (fun x hx => by
    have hx' := (hS_mem x).mp hx
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega)
  obtain ⟨pInv, hpInv⟩ := exists_mod_inv hq hndP
  have h1 := congrArg (fun t => (t * pInv) % q) hpeq
  have hl : (u ^ (q - 1) * prodMod q S % q * pInv) % q = u ^ (q - 1) % q := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
        Nat.mul_mod (u ^ (q - 1)) (prodMod q S * pInv) q, hpInv,
        Nat.mul_one, Nat.mod_mod]
  have hr : (prodMod q S % q * pInv) % q = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hpInv]
  rw [hl, hr] at h1
  exact h1

/-- Helper: if `u^4 % q = q - 1` and `u^k % q = 1` for odd prime `q`, then `8 ∣ k`. -/
private theorem eight_dvd_of_pow4_eq_neg1 {q u k : Nat} (hq : 3 ≤ q)
    (h4 : u ^ 4 % q = q - 1) (hk : u ^ k % q = 1) : 8 ∣ k := by
  have h8 : u ^ 8 % q = 1 := by
    have heq : u ^ 8 = u ^ 4 * u ^ 4 := by rw [← Nat.pow_add]
    rw [heq, Nat.mul_mod, h4]
    have hsq : (q - 1) * (q - 1) = (q - 2) * q + 1 := by
      have h1 : (q - 1) * q = (q - 1) * (q - 1) + (q - 1) := by
        have hq' : q = (q - 1) + 1 := by omega
        calc (q - 1) * q = (q - 1) * ((q - 1) + 1) := by rw [← hq']
          _ = (q - 1) * (q - 1) + (q - 1) := Nat.mul_succ ..
      have h2 : (q - 1) * q = (q - 2) * q + q := by
        have hq2 : q - 1 = (q - 2) + 1 := by omega
        calc (q - 1) * q = ((q - 2) + 1) * q := by rw [hq2]
          _ = (q - 2) * q + q := Nat.succ_mul ..
      omega
    rw [hsq, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
  have hpow_mul : ∀ a m : Nat, u ^ a % q = 1 → u ^ (a * m) % q = 1 := by
    intro a m ha; induction m with
    | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < q)]
    | succ m ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, ha, Nat.one_mul,
          Nat.mod_eq_of_lt (by omega : 1 < q)]
  have hrem : ∀ a b : Nat, u ^ a % q = 1 → u ^ b % q = 1 → u ^ (a % b) % q = 1 := by
    intro a b ha hb
    have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
    rw [hdiv, Nat.pow_add, Nat.mul_mod, hpow_mul b (a / b) hb, Nat.one_mul, Nat.mod_mod] at ha
    exact ha
  have hgcd : ∀ a b : Nat, u ^ a % q = 1 → u ^ b % q = 1 → u ^ (Nat.gcd a b) % q = 1 := by
    intro a b
    induction a using Nat.strongRecOn generalizing b with
    | ind a ih =>
      intro ha hb
      by_cases ha0 : a = 0
      · subst ha0; simpa using hb
      · rw [Nat.gcd_rec]
        exact ih (b % a) (Nat.mod_lt b (by omega)) a (hrem b a hb ha) ha
  have hg := hgcd 8 k h8 hk
  have hdvd : Nat.gcd 8 k ∣ 8 := Nat.gcd_dvd_left 8 k
  have hne4 : u ^ 4 % q ≠ 1 := by rw [h4]; omega
  match hg_eq : Nat.gcd 8 k with
  | 0 => simp [hg_eq] at hdvd
  | 1 =>
    rw [hg_eq] at hg
    have : u ^ 4 % q = 1 := by simpa using hpow_mul 1 4 hg
    exact absurd this hne4
  | 2 =>
    rw [hg_eq] at hg
    have : u ^ 4 % q = 1 := by simpa using hpow_mul 2 2 hg
    exact absurd this hne4
  | 3 => rw [hg_eq] at hdvd; simp at hdvd
  | 4 =>
    rw [hg_eq] at hg
    exact absurd hg hne4
  | 5 => rw [hg_eq] at hdvd; simp at hdvd
  | 6 => rw [hg_eq] at hdvd; simp at hdvd
  | 7 => rw [hg_eq] at hdvd; simp at hdvd
  | 8 => rw [← hg_eq]; exact Nat.gcd_dvd_right 8 k
  | n + 9 =>
    rw [hg_eq] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd; omega

/-- **Theorem 1 (`prime_mod8_of_dvd_fourth_sum`):**
If a prime `q` divides `a^4 + b^4` and does NOT divide both `a` and `b`,
then **`q = 2 ∨ q % 8 = 1`**! -/
theorem prime_mod8_of_dvd_fourth_sum {q a b : Nat} (hq : IsPrimeNat q)
    (hdvd : q ∣ a ^ 4 + b ^ 4) (hnd : ¬ (q ∣ a ∧ q ∣ b)) :
    q = 2 ∨ q % 8 = 1 := by
  by_cases hq2 : q = 2
  · left; exact hq2
  · right
    have hq3 : 3 ≤ q := by have := hq.1; omega
    -- WLOG `¬ (q ∣ b)` (by symmetry of `a^4 + b^4`).
    have hwlog : ∀ x y : Nat, q ∣ x ^ 4 + y ^ 4 → ¬ (q ∣ y) → q % 8 = 1 := by
      intro x y hxy hy
      obtain ⟨c, hc⟩ := exists_mod_inv hq hy
      let u := (x * c) % q
      have hu4_add : (u ^ 4 + 1) % q = 0 := by
        have hc4 : (y ^ 4 * c ^ 4) % q = 1 := by
          have : y ^ 4 * c ^ 4 = (y * c) ^ 4 := (Nat.mul_pow y c 4).symm
          rw [this, Nat.pow_mod, hc, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
        have hsum : ((x ^ 4 + y ^ 4) * c ^ 4) % q = 0 := by
          rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd hxy, Nat.zero_mul, Nat.zero_mod]
        rw [Nat.add_mul, Nat.add_mod, hc4] at hsum
        have hu4 : (x ^ 4 * c ^ 4) % q = u ^ 4 % q := by
          have : x ^ 4 * c ^ 4 = (x * c) ^ 4 := (Nat.mul_pow x c 4).symm
          rw [this, Nat.pow_mod, Nat.pow_mod]
        rw [hu4] at hsum
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at hsum ⊢
        rwa [Nat.mod_mod] at hsum
      have hu4 : u ^ 4 % q = q - 1 := by
        have hlt := Nat.mod_lt (u ^ 4) (by omega : 0 < q)
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at hu4_add
        by_cases hz : u ^ 4 % q = 0
        · rw [hz] at hu4_add; simp [Nat.mod_eq_of_lt (by omega : 1 < q)] at hu4_add
        · have hge : q ≤ u ^ 4 % q + 1 := by
            by_cases hlt' : u ^ 4 % q + 1 < q
            · rw [Nat.mod_eq_of_lt hlt'] at hu4_add; omega
            · omega
          omega
      have hu_nd : ¬ (q ∣ u) := by
        intro hdu
        have h0 : u ^ 4 % q = 0 := by
          rw [Nat.pow_mod, Nat.mod_eq_zero_of_dvd hdu, Nat.zero_pow (by omega), Nat.zero_mod]
        rw [h0] at hu4; omega
      have hflt := fermat_little_nat hq hu_nd
      have h8 := eight_dvd_of_pow4_eq_neg1 hq3 hu4 hflt
      obtain ⟨t, ht⟩ := h8
      omega
    by_cases hb : q ∣ b
    · have ha : ¬ (q ∣ a) := fun ha => hnd ⟨ha, hb⟩
      exact hwlog b a (by rwa [Nat.add_comm]) ha
    · exact hwlog a b hdvd hb

private theorem pow_dvd_pow_of_dvd {a b : Nat} (h : a ∣ b) (k : Nat) : a ^ k ∣ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_dvd_mul ih h

/-- **Theorem 2 (`mo513347_prime_mod8`):**
Every prime `p = (a / d)^4 + (b / d)^4` in lowest terms satisfies **`p = 2 ∨ p % 8 = 1`**! -/
theorem mo513347_prime_mod8 {p a b d : Nat} (hp : IsPrimeNat p)
    (hcop : Nat.gcd (Nat.gcd a b) d = 1)
    (heq : a ^ 4 + b ^ 4 = p * d ^ 4) :
    p = 2 ∨ p % 8 = 1 := by
  have hdvd : p ∣ a ^ 4 + b ^ 4 := ⟨d ^ 4, heq⟩
  have hnd : ¬ (p ∣ a ∧ p ∣ b) := by
    rintro ⟨ha, hb⟩
    have ha4 : p ^ 4 ∣ a ^ 4 := pow_dvd_pow_of_dvd ha 4
    have hb4 : p ^ 4 ∣ b ^ 4 := pow_dvd_pow_of_dvd hb 4
    have hsum4 : p ^ 4 ∣ p * d ^ 4 := by rw [← heq]; exact Nat.dvd_add ha4 hb4
    have hpow_split : p ^ 4 = p * p ^ 3 := by
      have : p ^ 4 = p ^ 3 * p := Nat.pow_succ p 3
      rw [this, Nat.mul_comm]
    rw [hpow_split] at hsum4
    have hp3_d4 : p ^ 3 ∣ d ^ 4 := (Nat.mul_dvd_mul_iff_left (by have := hp.1; omega)).mp hsum4
    have hp_d4 : p ∣ d ^ 4 := Nat.dvd_trans ⟨p ^ 2, by rw [Nat.pow_succ, Nat.mul_comm]⟩ hp3_d4
    have hd : p ∣ d := prime_dvd_pow hp hp_d4
    have hp_gcd : p ∣ Nat.gcd (Nat.gcd a b) d :=
      Nat.dvd_gcd (Nat.dvd_gcd ha hb) hd
    rw [hcop] at hp_gcd
    have := Nat.le_of_dvd (by omega) hp_gcd
    have := hp.1; omega
  exact prime_mod8_of_dvd_fourth_sum hp hdvd hnd

/-- **Theorem 3 (`mo513347_denom_prime_mod8`):**
Every prime divisor `q` of the reduced denominator `d` in `a^4 + b^4 = p * d^4`
(`gcd(gcd(a, b), d) = 1`) satisfies **`q % 8 = 1`**!
(In particular, `d` is ALWAYS odd and coprime to `3, 5, 7, 11, 13`!) -/
theorem mo513347_denom_prime_mod8 {p q a b d : Nat} (hq : IsPrimeNat q)
    (hcop : Nat.gcd (Nat.gcd a b) d = 1)
    (heq : a ^ 4 + b ^ 4 = p * d ^ 4)
    (hqd : q ∣ d) :
    q % 8 = 1 := by
  have hdvd_sum : q ∣ a ^ 4 + b ^ 4 := by
    rw [heq]
    exact Nat.dvd_trans (Nat.dvd_trans hqd ⟨d ^ 3, by rw [Nat.pow_succ, Nat.mul_comm]⟩)
      (Nat.dvd_mul_left _ p)
  have hnd : ¬ (q ∣ a ∧ q ∣ b) := by
    rintro ⟨ha, hb⟩
    have hq_gcd : q ∣ Nat.gcd (Nat.gcd a b) d :=
      Nat.dvd_gcd (Nat.dvd_gcd ha hb) hqd
    rw [hcop] at hq_gcd
    have := Nat.le_of_dvd (by omega) hq_gcd
    have := hq.1; omega
  cases prime_mod8_of_dvd_fourth_sum hq hdvd_sum hnd with
  | inr h8 => exact h8
  | inl hq2 =>
    exfalso
    subst hq2
    have h16 : 16 ∣ a ^ 4 + b ^ 4 := by
      rw [heq]
      have h16d : 16 ∣ d ^ 4 := pow_dvd_pow_of_dvd hqd 4
      exact Nat.dvd_trans h16d (Nat.dvd_mul_left _ p)
    have hmod : (a ^ 4 + b ^ 4) % 16 = 0 := Nat.mod_eq_zero_of_dvd h16
    have hpow4_mod16 : ∀ x : Nat, x ^ 4 % 16 = 0 ∨ x ^ 4 % 16 = 1 := by
      intro x
      rw [Nat.pow_mod]
      have hlt : x % 16 < 16 := Nat.mod_lt x (by omega)
      generalize x % 16 = r at hlt
      match r with
      | 0 => left; rfl
      | 1 => right; rfl
      | 2 => left; rfl
      | 3 => right; rfl
      | 4 => left; rfl
      | 5 => right; rfl
      | 6 => left; rfl
      | 7 => right; rfl
      | 8 => left; rfl
      | 9 => right; rfl
      | 10 => left; rfl
      | 11 => right; rfl
      | 12 => left; rfl
      | 13 => right; rfl
      | 14 => left; rfl
      | 15 => right; rfl
      | _ + 16 => omega
    have ha16 := hpow4_mod16 a
    have hb16 := hpow4_mod16 b
    rw [Nat.add_mod] at hmod
    have h2_0 : ∀ x : Nat, x ^ 4 % 16 = 0 → 2 ∣ x := by
      intro x hx
      have h2prime : IsPrimeNat 2 := ⟨by omega, fun k hk => by
        have := Nat.le_of_dvd (by omega) hk
        match k with
        | 0 => simp at hk
        | 1 => left; rfl
        | 2 => right; rfl
        | _ + 3 => omega⟩
      exact prime_dvd_pow h2prime (Nat.dvd_trans (by decide : 2 ∣ 16) (Nat.dvd_of_mod_eq_zero hx))
    rcases ha16 with ha0 | ha1 <;> rcases hb16 with hb0 | hb1
    · exact hnd ⟨h2_0 a ha0, h2_0 b hb0⟩
    · rw [ha0, hb1] at hmod; simp at hmod
    · rw [ha1, hb0] at hmod; simp at hmod
    · rw [ha1, hb1] at hmod; simp at hmod

/-- Concrete small witnesses: `2, 17, 97, 257, 337` are sums of two fourth powers. -/
theorem mo513347_small_witnesses :
    (1 ^ 4 + 1 ^ 4 = 2) ∧
    (1 ^ 4 + 2 ^ 4 = 17) ∧
    (2 ^ 4 + 3 ^ 4 = 97) ∧
    (1 ^ 4 + 4 ^ 4 = 257) ∧
    (3 ^ 4 + 4 ^ 4 = 337) := by
  decide

end MO513347
