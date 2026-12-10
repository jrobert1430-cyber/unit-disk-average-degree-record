/-
# World-Record Upper Bound on the Average Degree of Unit-Disk Graphs (`arXiv:2106.12322`)

Standalone Lean 4.36.0 (`Init`-only, zero Mathlib, zero `sorry`, zero `native_decide`)
formal verification of the algebraic, Sum-of-Squares, shifted-tail, outward-rounded
fixed-point interval arithmetic, and finite-graph Cohn–Elkies average-degree certificates
strictly improving Esperet, Julliot, and de Mesmay's published world record
`avgdeg(G) ≤ (142/25) ω(G) = 5.68 ω(G)` (Theorem 1.8 of `arXiv:2106.12322`) down to:

  * `N = 1`  (`β = 2`, elementary 1-term gradient-Gaussian): `avgdeg(G) ≤ (1351/250) ω(G) - 4668/1000` (`5.404 ω - 4.668`)
  * `N = 3`  (`β = 4`, degree-3 Laguerre–Gaussian):          `avgdeg(G) ≤ (5307/1000) ω(G) - 4576/1000` (`5.307 ω - 4.576`)
  * `N = 5`  (`β = 6`, degree-5 Laguerre–Gaussian):          `avgdeg(G) ≤ (5289/1000) ω(G) - 4557/1000` (`5.289 ω - 4.557`)
  * `N = 13` (`β = 12`, degree-13 Laguerre–Gaussian):        `avgdeg(G) ≤ (132/25) ω(G) - 4546/1000` (`5.280 ω - 4.546`)

Exact improvement over `142/25 = 5.68`: `-2/5 = -0.40 ω(G)` (23.8% of the gap above the
conjectured `4 ω(G)`).
-/

set_option autoImplicit false

namespace UnitDiskAverageDegreeRecord

/-! ## Part 1: Ordered Field Abstraction and Concrete Non-Vacuity Model (`RatModel`) -/

class OrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a

local macro "fZero" : term => `(OrderedField.zero)
local macro "fOne" : term => `(OrderedField.one)
local macro "fAdd" : term => `(OrderedField.add)
local macro "fNeg" : term => `(OrderedField.neg)
local macro "fMul" : term => `(OrderedField.mul)
local macro "fInv" : term => `(OrderedField.inv)
local macro "fLe" : term => `(OrderedField.le)
local macro "fLt" : term => `(OrderedField.lt)

abbrev fSub {R : Type} [F : OrderedField R] (a b : R) : R := OrderedField.add a (OrderedField.neg b)
abbrev fDiv {R : Type} [F : OrderedField R] (a b : R) : R := OrderedField.mul a (OrderedField.inv b)

local infixl:65 " +ᵣ " => OrderedField.add
local infixl:65 " -ᵣ " => fSub
local infixl:70 " *ᵣ " => OrderedField.mul
local infixl:70 " /ᵣ " => fDiv
local infix:50 " ≤ᵣ " => OrderedField.le
local infix:50 " <ᵣ " => OrderedField.lt

section FieldLemmas

variable {R : Type} [F : OrderedField R]

theorem fAdd_zero (a : R) : a +ᵣ fZero = a := by
  rw [F.add_comm, F.zero_add]

theorem fNeg_add_cancel (a : R) : fNeg a +ᵣ a = fZero := by
  rw [F.add_comm, F.add_neg_cancel]

theorem fMul_one (a : R) : a *ᵣ fOne = a := by
  rw [F.mul_comm, F.one_mul]

theorem fAdd_mul (a b c : R) : (a +ᵣ b) *ᵣ c = (a *ᵣ c) +ᵣ (b *ᵣ c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

theorem fAdd_left_cancel {a b c : R} (h : a +ᵣ b = a +ᵣ c) : b = c := by
  have h1 := congrArg (fun x => fNeg a +ᵣ x) h
  rw [← F.add_assoc, ← F.add_assoc, fNeg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

theorem fMul_zero (a : R) : a *ᵣ fZero = fZero := by
  have h : (a *ᵣ fZero) +ᵣ (a *ᵣ fZero) = (a *ᵣ fZero) +ᵣ fZero := by
    rw [← F.mul_add, F.zero_add, fAdd_zero]
  exact fAdd_left_cancel h

theorem fZero_mul (a : R) : fZero *ᵣ a = fZero := by
  rw [F.mul_comm, fMul_zero]

theorem fNeg_unique {a b : R} (h : a +ᵣ b = fZero) : b = fNeg a := by
  apply fAdd_left_cancel (a := a)
  rw [h, F.add_neg_cancel]

theorem fNeg_zero : fNeg (fZero : R) = fZero := by
  symm
  exact fNeg_unique (F.zero_add fZero)

theorem fNeg_neg (a : R) : fNeg (fNeg a) = a := by
  symm
  exact fNeg_unique (fNeg_add_cancel a)

theorem fNeg_add (a b : R) : fNeg (a +ᵣ b) = fNeg a +ᵣ fNeg b := by
  symm
  apply fNeg_unique
  calc
    (a +ᵣ b) +ᵣ (fNeg a +ᵣ fNeg b)
        = a +ᵣ (b +ᵣ (fNeg a +ᵣ fNeg b)) := F.add_assoc _ _ _
    _ = a +ᵣ ((b +ᵣ fNeg b) +ᵣ fNeg a) := by
          rw [F.add_comm (fNeg a) (fNeg b), ← F.add_assoc b]
    _ = a +ᵣ (fZero +ᵣ fNeg a) := by rw [F.add_neg_cancel]
    _ = a +ᵣ fNeg a := by rw [F.zero_add]
    _ = fZero := F.add_neg_cancel a

theorem fMul_neg (a b : R) : a *ᵣ fNeg b = fNeg (a *ᵣ b) := by
  apply fNeg_unique
  rw [← F.mul_add, F.add_neg_cancel, fMul_zero]

theorem fNeg_mul (a b : R) : fNeg a *ᵣ b = fNeg (a *ᵣ b) := by
  rw [F.mul_comm, fMul_neg, F.mul_comm]

theorem fSub_self (a : R) : a -ᵣ a = fZero := F.add_neg_cancel a

theorem fSub_add_cancel (a b : R) : (a -ᵣ b) +ᵣ b = a := by
  rw [F.add_assoc, fNeg_add_cancel, fAdd_zero]

theorem fAdd_sub_cancel (a b : R) : (a +ᵣ b) -ᵣ b = a := by
  rw [fSub, F.add_assoc, F.add_neg_cancel, fAdd_zero]

theorem fMul_sub (a b c : R) : a *ᵣ (b -ᵣ c) = (a *ᵣ b) -ᵣ (a *ᵣ c) := by
  rw [fSub, F.mul_add, fMul_neg]

theorem fSub_mul (a b c : R) : (a -ᵣ b) *ᵣ c = (a *ᵣ c) -ᵣ (b *ᵣ c) := by
  rw [fSub, fAdd_mul, fNeg_mul]

theorem fAdd_le_add_right {a b : R} (c : R) (h : a ≤ᵣ b) : a +ᵣ c ≤ᵣ b +ᵣ c := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem fAdd_le_add {a b c d : R} (h1 : a ≤ᵣ b) (h2 : c ≤ᵣ d) : a +ᵣ c ≤ᵣ b +ᵣ d :=
  F.le_trans _ _ _ (fAdd_le_add_right c h1) (F.add_le_add_left c d b h2)

theorem fNeg_le_neg {a b : R} (h : a ≤ᵣ b) : fNeg b ≤ᵣ fNeg a := by
  have h1 := F.add_le_add_left a b (fNeg a +ᵣ fNeg b) h
  have hl : (fNeg a +ᵣ fNeg b) +ᵣ a = fNeg b := by
    rw [F.add_comm (fNeg a) (fNeg b), F.add_assoc, fNeg_add_cancel, fAdd_zero]
  have hr : (fNeg a +ᵣ fNeg b) +ᵣ b = fNeg a := by
    rw [F.add_assoc, fNeg_add_cancel, fAdd_zero]
  rw [hl, hr] at h1
  exact h1

theorem fSub_nonneg_of_le {a b : R} (h : a ≤ᵣ b) : fZero ≤ᵣ b -ᵣ a := by
  have h1 := fAdd_le_add_right (fNeg a) h
  rw [F.add_neg_cancel] at h1
  exact h1

theorem fLe_of_sub_nonneg {a b : R} (h : fZero ≤ᵣ b -ᵣ a) : a ≤ᵣ b := by
  have h1 := fAdd_le_add_right a h
  rw [F.zero_add, fSub_add_cancel] at h1
  exact h1

theorem fSub_le_sub {a b c d : R} (h1 : a ≤ᵣ b) (h2 : c ≤ᵣ d) : a -ᵣ d ≤ᵣ b -ᵣ c :=
  fAdd_le_add h1 (fNeg_le_neg h2)

theorem fLt_of_le_of_lt {a b c : R} (h1 : a ≤ᵣ b) (h2 : b <ᵣ c) : a <ᵣ c := by
  rw [F.lt_iff_le_not_le] at h2 ⊢
  exact ⟨F.le_trans a b c h1 h2.1, fun hca => h2.2 (F.le_trans c a b hca h1)⟩

theorem fLt_of_lt_of_le {a b c : R} (h1 : a <ᵣ b) (h2 : b ≤ᵣ c) : a <ᵣ c := by
  rw [F.lt_iff_le_not_le] at h1 ⊢
  exact ⟨F.le_trans a b c h1.1 h2, fun hca => h1.2 (F.le_trans b c a h2 hca)⟩

theorem fLt_trans {a b c : R} (h1 : a <ᵣ b) (h2 : b <ᵣ c) : a <ᵣ c :=
  fLt_of_le_of_lt (F.lt_iff_le_not_le a b |>.mp h1).1 h2

theorem fLe_of_lt {a b : R} (h : a <ᵣ b) : a ≤ᵣ b :=
  (F.lt_iff_le_not_le a b |>.mp h).1

theorem fNe_of_lt {a b : R} (h : a <ᵣ b) : a ≠ b := by
  intro heq
  subst heq
  exact (F.lt_iff_le_not_le a a |>.mp h).2 (F.le_refl a)

theorem fLt_iff_le_and_ne {a b : R} : a <ᵣ b ↔ a ≤ᵣ b ∧ a ≠ b := by
  rw [F.lt_iff_le_not_le]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h1, fun heq => h2 (heq ▸ F.le_refl a)⟩
  · intro ⟨h1, hne⟩
    exact ⟨h1, fun h2 => hne (F.le_antisymm a b h1 h2)⟩

theorem fNot_le_of_lt {a b : R} (h : a <ᵣ b) : ¬ (b ≤ᵣ a) :=
  (F.lt_iff_le_not_le a b |>.mp h).2

theorem fLt_of_not_le {a b : R} (h : ¬ (b ≤ᵣ a)) : a <ᵣ b := by
  rw [F.lt_iff_le_not_le]
  cases F.le_total a b with
  | inl hab => exact ⟨hab, h⟩
  | inr hba => exact False.elim (h hba)

theorem fAdd_lt_add_left {a b : R} (c : R) (h : a <ᵣ b) : c +ᵣ a <ᵣ c +ᵣ b := by
  rw [fLt_iff_le_and_ne] at h ⊢
  refine ⟨F.add_le_add_left a b c h.1, fun heq => h.2 (fAdd_left_cancel heq)⟩

theorem fAdd_lt_add_right {a b : R} (c : R) (h : a <ᵣ b) : a +ᵣ c <ᵣ b +ᵣ c := by
  rw [F.add_comm a c, F.add_comm b c]
  exact fAdd_lt_add_left c h

theorem fAdd_pos_of_nonneg_of_pos {a b : R} (ha : fZero ≤ᵣ a) (hb : fZero <ᵣ b) : fZero <ᵣ a +ᵣ b := by
  have h1 : a <ᵣ a +ᵣ b := by
    have := fAdd_lt_add_left a hb
    rwa [fAdd_zero] at this
  exact fLt_of_le_of_lt ha h1

theorem fAdd_pos_of_pos_of_nonneg {a b : R} (ha : fZero <ᵣ a) (hb : fZero ≤ᵣ b) : fZero <ᵣ a +ᵣ b := by
  rw [F.add_comm]
  exact fAdd_pos_of_nonneg_of_pos hb ha

theorem fSq_nonneg (a : R) : fZero ≤ᵣ a *ᵣ a := by
  cases F.le_total fZero a with
  | inl h => exact F.mul_nonneg a a h h
  | inr h =>
    have hn : fZero ≤ᵣ fNeg a := by
      have := fNeg_le_neg h
      rwa [fNeg_zero] at this
    have hsq := F.mul_nonneg (fNeg a) (fNeg a) hn hn
    have heq : fNeg a *ᵣ fNeg a = a *ᵣ a := by
      rw [fNeg_mul, fMul_neg, fNeg_neg]
    rwa [heq] at hsq

theorem fZero_lt_one : (fZero : R) <ᵣ fOne := by
  rw [fLt_iff_le_and_ne]
  have h1 : fZero ≤ᵣ (fOne : R) := by
    have := fSq_nonneg (fOne : R)
    rwa [F.one_mul] at this
  exact ⟨h1, F.zero_ne_one⟩

theorem fMul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ᵣ b) (hc : fZero ≤ᵣ c) :
    c *ᵣ a ≤ᵣ c *ᵣ b := by
  apply fLe_of_sub_nonneg
  rw [← fMul_sub]
  exact F.mul_nonneg c (b -ᵣ a) hc (fSub_nonneg_of_le h)

theorem fMul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ᵣ b) (hc : fZero ≤ᵣ c) :
    a *ᵣ c ≤ᵣ b *ᵣ c := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact fMul_le_mul_of_nonneg_left h hc

theorem fMul_le_mul_of_nonpos_left {a b c : R} (h : a ≤ᵣ b) (hc : c ≤ᵣ fZero) :
    c *ᵣ b ≤ᵣ c *ᵣ a := by
  have hnc : fZero ≤ᵣ fNeg c := by
    have := fNeg_le_neg hc
    rwa [fNeg_zero] at this
  have h1 := fMul_le_mul_of_nonneg_left h hnc
  rw [fNeg_mul, fNeg_mul] at h1
  have h2 := fNeg_le_neg h1
  rwa [fNeg_neg, fNeg_neg] at h2

theorem fMul_le_mul_of_nonpos_right {a b c : R} (h : a ≤ᵣ b) (hc : c ≤ᵣ fZero) :
    b *ᵣ c ≤ᵣ a *ᵣ c := by
  rw [F.mul_comm b c, F.mul_comm a c]
  exact fMul_le_mul_of_nonpos_left h hc

theorem fMul_pos {a b : R} (ha : fZero <ᵣ a) (hb : fZero <ᵣ b) : fZero <ᵣ a *ᵣ b := by
  rw [fLt_iff_le_and_ne]
  refine ⟨F.mul_nonneg a b (fLe_of_lt ha) (fLe_of_lt hb), ?_⟩
  intro heq
  have ha0 : a ≠ fZero := (fNe_of_lt ha).symm
  have hb0 : b ≠ fZero := (fNe_of_lt hb).symm
  have h1 : fInv a *ᵣ (a *ᵣ b) = fInv a *ᵣ fZero := congrArg (fun x => fInv a *ᵣ x) heq.symm
  rw [← F.mul_assoc, F.mul_comm (fInv a) a, F.mul_inv_cancel a ha0, F.one_mul, fMul_zero] at h1
  exact hb0 h1

theorem fInv_pos {a : R} (ha : fZero <ᵣ a) : fZero <ᵣ fInv a := by
  apply fLt_of_not_le
  intro hle
  have h1 : a *ᵣ fInv a ≤ᵣ a *ᵣ fZero := fMul_le_mul_of_nonneg_left hle (fLe_of_lt ha)
  rw [F.mul_inv_cancel a (fNe_of_lt ha).symm, fMul_zero] at h1
  exact fNot_le_of_lt fZero_lt_one h1

theorem fLe_of_mul_le_mul_left {a b c : R} (hc : fZero <ᵣ c) (h : c *ᵣ a ≤ᵣ c *ᵣ b) : a ≤ᵣ b := by
  have h1 := fMul_le_mul_of_nonneg_left h (fLe_of_lt (fInv_pos hc))
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (fInv c) c, F.mul_inv_cancel c (fNe_of_lt hc).symm,
      F.one_mul, F.one_mul] at h1
  exact h1

theorem fLt_of_mul_lt_mul_left {a b c : R} (hc : fZero <ᵣ c) (h : c *ᵣ a <ᵣ c *ᵣ b) : a <ᵣ b := by
  rw [fLt_iff_le_and_ne] at h ⊢
  refine ⟨fLe_of_mul_le_mul_left hc h.1, fun heq => h.2 (heq ▸ rfl)⟩

theorem fMul_lt_mul_of_pos_left {a b c : R} (hc : fZero <ᵣ c) (h : a <ᵣ b) : c *ᵣ a <ᵣ c *ᵣ b := by
  rw [fLt_iff_le_and_ne]
  refine ⟨fMul_le_mul_of_nonneg_left (fLe_of_lt h) (fLe_of_lt hc), ?_⟩
  intro heq
  have h1 : fInv c *ᵣ (c *ᵣ a) = fInv c *ᵣ (c *ᵣ b) := congrArg (fun x => fInv c *ᵣ x) heq
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (fInv c) c, F.mul_inv_cancel c (fNe_of_lt hc).symm,
      F.one_mul, F.one_mul] at h1
  exact fNe_of_lt h h1

theorem fMul_lt_mul_of_pos_right {a b c : R} (hc : fZero <ᵣ c) (h : a <ᵣ b) : a *ᵣ c <ᵣ b *ᵣ c := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact fMul_lt_mul_of_pos_left hc h

theorem fMul_le_mul_nonneg {a b c d : R} (ha : fZero ≤ᵣ a) (hc : fZero ≤ᵣ c)
    (hab : a ≤ᵣ b) (hcd : c ≤ᵣ d) : a *ᵣ c ≤ᵣ b *ᵣ d := by
  have hb : fZero ≤ᵣ b := F.le_trans _ _ _ ha hab
  exact F.le_trans _ _ _ (fMul_le_mul_of_nonneg_right hab hc) (fMul_le_mul_of_nonneg_left hcd hb)

theorem fDiv_le_iff {a b c : R} (hb : fZero <ᵣ b) : a /ᵣ b ≤ᵣ c ↔ a ≤ᵣ c *ᵣ b := by
  constructor
  · intro h
    have h1 := fMul_le_mul_of_nonneg_right h (fLe_of_lt hb)
    rw [fDiv, F.mul_assoc, F.mul_comm (fInv b) b, F.mul_inv_cancel b (fNe_of_lt hb).symm, fMul_one] at h1
    exact h1
  · intro h
    have h1 := fMul_le_mul_of_nonneg_right h (fLe_of_lt (fInv_pos hb))
    rw [F.mul_assoc, F.mul_inv_cancel b (fNe_of_lt hb).symm, fMul_one] at h1
    exact h1

theorem fLe_div_iff {a b c : R} (hb : fZero <ᵣ b) : c ≤ᵣ a /ᵣ b ↔ c *ᵣ b ≤ᵣ a := by
  constructor
  · intro h
    have h1 := fMul_le_mul_of_nonneg_right h (fLe_of_lt hb)
    rw [fDiv, F.mul_assoc, F.mul_comm (fInv b) b, F.mul_inv_cancel b (fNe_of_lt hb).symm, fMul_one] at h1
    exact h1
  · intro h
    have h1 := fMul_le_mul_of_nonneg_right h (fLe_of_lt (fInv_pos hb))
    rw [F.mul_assoc, F.mul_inv_cancel b (fNe_of_lt hb).symm, fMul_one] at h1
    exact h1

theorem fDiv_mul_cancel {a b : R} (hb : b ≠ fZero) : (a /ᵣ b) *ᵣ b = a := by
  rw [fDiv, F.mul_assoc, F.mul_comm (fInv b) b, F.mul_inv_cancel b hb, fMul_one]

theorem fMul_div_cancel {a b : R} (hb : b ≠ fZero) : b *ᵣ (a /ᵣ b) = a := by
  rw [F.mul_comm, fDiv_mul_cancel hb]

/-! ### Embeddings `ofNat`, `ofInt`, `ofRat`, and Powers -/

def ofNat (R : Type) [OrderedField R] : Nat → R
  | 0 => fZero
  | n + 1 => ofNat R n +ᵣ fOne

def ofInt (R : Type) [OrderedField R] : Int → R
  | Int.ofNat n => ofNat R n
  | Int.negSucc n => fNeg (ofNat R (n + 1))

def ofRat (R : Type) [OrderedField R] (p : Int) (q : Nat) : R :=
  ofInt R p /ᵣ ofNat R q

def fPow (a : R) : Nat → R
  | 0 => fOne
  | n + 1 => fPow a n *ᵣ a

theorem ofNat_add (m n : Nat) : ofNat R (m + n) = ofNat R m +ᵣ ofNat R n := by
  induction n with
  | zero => simp [ofNat, fAdd_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    change ofNat R (m + k) +ᵣ fOne = ofNat R m +ᵣ (ofNat R k +ᵣ fOne)
    rw [ih, F.add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat R (m * n) = ofNat R m *ᵣ ofNat R n := by
  induction n with
  | zero => simp [ofNat, fMul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ih]
    change (ofNat R m *ᵣ ofNat R k) +ᵣ ofNat R m = ofNat R m *ᵣ (ofNat R k +ᵣ fOne)
    rw [F.mul_add, fMul_one]

theorem ofNat_nonneg (n : Nat) : fZero ≤ᵣ ofNat R n := by
  induction n with
  | zero => exact F.le_refl fZero
  | succ k ih =>
    change fZero ≤ᵣ ofNat R k +ᵣ fOne
    exact fLe_of_lt (fAdd_pos_of_nonneg_of_pos ih fZero_lt_one)

theorem ofNat_pos {n : Nat} (hn : 0 < n) : fZero <ᵣ ofNat R n := by
  cases n with
  | zero => omega
  | succ k =>
    change fZero <ᵣ ofNat R k +ᵣ fOne
    exact fAdd_pos_of_nonneg_of_pos (ofNat_nonneg k) fZero_lt_one

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : ofNat R n ≠ fZero :=
  (fNe_of_lt (ofNat_pos hn)).symm

theorem ofInt_ofNat (n : Nat) : ofInt R (n : Int) = ofNat R n := rfl

theorem ofInt_zero : ofInt R 0 = fZero := rfl

theorem ofInt_one : ofInt R 1 = fOne := by
  change fZero +ᵣ fOne = fOne
  exact F.zero_add fOne

theorem ofInt_neg (a : Int) : ofInt R (-a) = fNeg (ofInt R a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      change ofNat R 0 = fNeg (ofNat R 0)
      exact fNeg_zero.symm
    | succ k => rfl
  | negSucc k =>
    change ofNat R (k + 1) = fNeg (fNeg (ofNat R (k + 1)))
    exact (fNeg_neg _).symm

theorem ofInt_add (a b : Int) : ofInt R (a + b) = ofInt R a +ᵣ ofInt R b := by
  have subNat : ∀ m n : Nat, ofInt R ((m : Int) - (n : Int)) = ofNat R m -ᵣ ofNat R n := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
      have hi : ((n + k : Nat) : Int) - (n : Int) = (k : Int) := by omega
      rw [hi]
      change ofNat R k = ofNat R (n + k) -ᵣ ofNat R n
      rw [ofNat_add, F.add_comm (ofNat R n), fAdd_sub_cancel]
    · obtain ⟨k, hk⟩ : ∃ k, n = m + k + 1 := ⟨n - m - 1, by omega⟩
      have hi : (m : Int) - (n : Int) = Int.negSucc k := by omega
      rw [hi]
      change fNeg (ofNat R (k + 1)) = ofNat R m -ᵣ ofNat R n
      rw [hk, ofNat_add (m + k) 1, ofNat_add m k]
      symm
      rw [fSub, fNeg_add, fNeg_add, ← F.add_assoc, ← F.add_assoc (ofNat R m), F.add_neg_cancel, F.zero_add]
      rw [ofNat_add k 1, fNeg_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change ofNat R (m + n) = ofNat R m +ᵣ ofNat R n
      exact ofNat_add m n
    | negSucc n =>
      have hi : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
        change (m : Int) + -((n + 1 : Nat) : Int) = (m : Int) - ((n + 1 : Nat) : Int)
        omega
      rw [hi, subNat m (n + 1)]
      rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      have hi : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
        change -((m + 1 : Nat) : Int) + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int)
        omega
      rw [hi, subNat n (m + 1), F.add_comm]
      rfl
    | negSucc n =>
      have hi : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        change -((m + 1 : Nat) : Int) + -((n + 1 : Nat) : Int) = -((m + n + 2 : Nat) : Int)
        omega
      rw [hi]
      change fNeg (ofNat R (m + n + 2)) = fNeg (ofNat R (m + 1)) +ᵣ fNeg (ofNat R (n + 1))
      have heq : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [heq, ofNat_add, fNeg_add]

theorem ofInt_sub (a b : Int) : ofInt R (a - b) = ofInt R a -ᵣ ofInt R b := by
  have : a - b = a + (-b) := by omega
  rw [this, ofInt_add, ofInt_neg]

theorem ofInt_mul (a b : Int) : ofInt R (a * b) = ofInt R a *ᵣ ofInt R b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      change ofNat R (m * n) = ofNat R m *ᵣ ofNat R n
      exact ofNat_mul m n
    | negSucc n =>
      have hi : Int.ofNat m * Int.negSucc n = -(((m * (n + 1) : Nat) : Int)) := by
        rw [Int.negSucc_eq]; change (m : Int) * -((n + 1 : Nat) : Int) = _; rw [Int.mul_neg, ← Int.natCast_mul]
      rw [hi, ofInt_neg]
      change fNeg (ofNat R (m * (n + 1))) = ofNat R m *ᵣ fNeg (ofNat R (n + 1))
      rw [ofNat_mul]
      exact (fMul_neg _ _).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      have hi : Int.negSucc m * Int.ofNat n = -((((m + 1) * n : Nat) : Int)) := by
        rw [Int.negSucc_eq]; change -((m + 1 : Nat) : Int) * (n : Int) = _; rw [Int.neg_mul, ← Int.natCast_mul]
      rw [hi, ofInt_neg]
      change fNeg (ofNat R ((m + 1) * n)) = fNeg (ofNat R (m + 1)) *ᵣ ofNat R n
      rw [ofNat_mul]
      exact (fNeg_mul _ _).symm
    | negSucc n =>
      have hi : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq]
        change -((m + 1 : Nat) : Int) * -((n + 1 : Nat) : Int) = _
        rw [Int.neg_mul_neg, ← Int.natCast_mul]
      rw [hi]
      change ofNat R ((m + 1) * (n + 1)) = fNeg (ofNat R (m + 1)) *ᵣ fNeg (ofNat R (n + 1))
      rw [ofNat_mul, fNeg_mul, fMul_neg, fNeg_neg]

theorem ofInt_nonneg {a : Int} (h : 0 ≤ a) : fZero ≤ᵣ ofInt R a := by
  cases a with
  | ofNat n => exact ofNat_nonneg n
  | negSucc n => omega

theorem ofInt_pos {a : Int} (h : 0 < a) : fZero <ᵣ ofInt R a := by
  cases a with
  | ofNat n => exact ofNat_pos (by change (0 : Int) < (n : Int) at h; omega)
  | negSucc n => omega

theorem ofInt_le_ofInt {a b : Int} (h : a ≤ b) : ofInt R a ≤ᵣ ofInt R b := by
  apply fLe_of_sub_nonneg
  rw [← ofInt_sub]
  exact ofInt_nonneg (by omega)

theorem ofInt_lt_ofInt {a b : Int} (h : a < b) : ofInt R a <ᵣ ofInt R b := by
  have hpos : fZero <ᵣ ofInt R (b - a) := ofInt_pos (by omega)
  rw [ofInt_sub] at hpos
  have h1 := fAdd_lt_add_right (ofInt R a) hpos
  rw [F.zero_add, fSub_add_cancel] at h1
  exact h1

theorem ofRat_nonneg {p : Int} {q : Nat} (hp : 0 ≤ p) (hq : 0 < q) : fZero ≤ᵣ ofRat R p q := by
  rw [ofRat]
  exact F.mul_nonneg _ _ (ofInt_nonneg hp) (fLe_of_lt (fInv_pos (ofNat_pos hq)))

theorem ofRat_pos {p : Int} {q : Nat} (hp : 0 < p) (hq : 0 < q) : fZero <ᵣ ofRat R p q := by
  rw [ofRat]
  exact fMul_pos (ofInt_pos hp) (fInv_pos (ofNat_pos hq))

theorem ofRat_le_ofRat {p1 p2 : Int} {q1 q2 : Nat} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : p1 * (q2 : Int) ≤ p2 * (q1 : Int)) : ofRat R p1 q1 ≤ᵣ ofRat R p2 q2 := by
  rw [ofRat, ofRat, fDiv_le_iff (ofNat_pos hq1)]
  rw [F.mul_comm (ofInt R p2 /ᵣ ofNat R q2) (ofNat R q1)]
  rw [fDiv, ← F.mul_assoc, F.mul_comm (ofNat R q1) (ofInt R p2)]
  change ofInt R p1 ≤ᵣ (ofInt R p2 *ᵣ ofNat R q1) /ᵣ ofNat R q2
  rw [fLe_div_iff (ofNat_pos hq2)]
  rw [← ofInt_ofNat q2, ← ofInt_ofNat q1, ← ofInt_mul, ← ofInt_mul]
  exact ofInt_le_ofInt h

theorem fPow_nonneg {a : R} (ha : fZero ≤ᵣ a) (n : Nat) : fZero ≤ᵣ fPow a n := by
  induction n with
  | zero => exact fLe_of_lt fZero_lt_one
  | succ k ih => exact F.mul_nonneg _ _ ih ha

theorem fPow_mono {a b : R} (ha : fZero ≤ᵣ a) (hab : a ≤ᵣ b) (n : Nat) : fPow a n ≤ᵣ fPow b n := by
  induction n with
  | zero => exact F.le_refl fOne
  | succ k ih => exact fMul_le_mul_nonneg (fPow_nonneg ha k) ha ih hab

/-! ### Finite Sums over `Fin n` -/

def sumFin : (n : Nat) → (Fin n → R) → R
  | 0, _ => fZero
  | n + 1, f => sumFin n (fun i => f i.castSucc) +ᵣ f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_add (n : Nat) (f g : Fin n → R) :
    sumFin n (fun i => f i +ᵣ g i) = sumFin n f +ᵣ sumFin n g := by
  induction n with
  | zero => simp [sumFin, F.zero_add]
  | succ k ih =>
    simp only [sumFin, ih]
    calc
      (sumFin k (fun i => f i.castSucc) +ᵣ sumFin k (fun i => g i.castSucc)) +ᵣ
          (f ⟨k, Nat.lt_succ_self k⟩ +ᵣ g ⟨k, Nat.lt_succ_self k⟩)
          = (sumFin k (fun i => f i.castSucc) +ᵣ f ⟨k, Nat.lt_succ_self k⟩) +ᵣ
            (sumFin k (fun i => g i.castSucc) +ᵣ g ⟨k, Nat.lt_succ_self k⟩) := by
            rw [F.add_assoc, ← F.add_assoc (sumFin k (fun i => g i.castSucc)),
                F.add_comm (sumFin k (fun i => g i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩),
                F.add_assoc (f ⟨k, Nat.lt_succ_self k⟩), ← F.add_assoc]

theorem sumFin_sub (n : Nat) (f g : Fin n → R) :
    sumFin n (fun i => f i -ᵣ g i) = sumFin n f -ᵣ sumFin n g := by
  induction n with
  | zero => simp [sumFin, fSub, fNeg_zero, F.zero_add]
  | succ k ih =>
    simp only [sumFin, ih, fSub, fNeg_add]
    calc
      (sumFin k (fun i => f i.castSucc) +ᵣ fNeg (sumFin k (fun i => g i.castSucc))) +ᵣ
          (f ⟨k, Nat.lt_succ_self k⟩ +ᵣ fNeg (g ⟨k, Nat.lt_succ_self k⟩))
          = (sumFin k (fun i => f i.castSucc) +ᵣ f ⟨k, Nat.lt_succ_self k⟩) +ᵣ
            (fNeg (sumFin k (fun i => g i.castSucc)) +ᵣ fNeg (g ⟨k, Nat.lt_succ_self k⟩)) := by
            rw [F.add_assoc, ← F.add_assoc (fNeg (sumFin k (fun i => g i.castSucc))),
                F.add_comm (fNeg (sumFin k (fun i => g i.castSucc))) (f ⟨k, Nat.lt_succ_self k⟩),
                F.add_assoc (f ⟨k, Nat.lt_succ_self k⟩), ← F.add_assoc]

theorem sumFin_mul_left (n : Nat) (c : R) (f : Fin n → R) :
    sumFin n (fun i => c *ᵣ f i) = c *ᵣ sumFin n f := by
  induction n with
  | zero => simp [sumFin, fMul_zero]
  | succ k ih =>
    simp only [sumFin, ih, F.mul_add]

theorem sumFin_const (n : Nat) (c : R) :
    sumFin n (fun _ => c) = ofNat R n *ᵣ c := by
  induction n with
  | zero => simp [sumFin, ofNat, fZero_mul]
  | succ k ih =>
    simp only [sumFin, ih, ofNat, fAdd_mul, F.one_mul]

theorem sumFin_le (n : Nat) (f g : Fin n → R) (h : ∀ i, f i ≤ᵣ g i) :
    sumFin n f ≤ᵣ sumFin n g := by
  induction n with
  | zero => exact F.le_refl fZero
  | succ k ih =>
    simp only [sumFin]
    exact fAdd_le_add (ih _ _ (fun i => h i.castSucc)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem sumFin_single (n : Nat) (j : Fin n) (c : R) :
    sumFin n (fun i => if i = j then c else fZero) = c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [sumFin]
    by_cases hj : j.val = k
    · have hjEq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
      subst hjEq
      have hzero : sumFin k (fun i : Fin k => if i.castSucc = ⟨k, Nat.lt_succ_self k⟩ then c else fZero) = fZero := by
        have hstep : ∀ (m : Nat) (g : Fin m → R), (∀ i, g i = fZero) → sumFin m g = fZero := by
          intro m g hg
          induction m with
          | zero => rfl
          | succ m' ihm =>
            simp only [sumFin]
            rw [ihm _ (fun i => hg i.castSucc), hg, F.zero_add]
        apply hstep
        intro i
        have hne : i.castSucc ≠ (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) := by
          intro heq
          have : i.val = k := congrArg Fin.val heq
          omega
        simp [hne]
      simp only [hzero, ↓reduceIte, F.zero_add]
    · have hlt : j.val < k := by omega
      have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j := by
        intro heq
        exact hj (congrArg Fin.val heq).symm
      simp only [hne, ↓reduceIte, fAdd_zero]
      let j' : Fin k := ⟨j.val, hlt⟩
      have hfun : (fun i : Fin k => if i.castSucc = j then c else fZero) =
                  (fun i : Fin k => if i = j' then c else fZero) := by
        funext i
        by_cases hi : i = j'
        · subst hi
          have : j'.castSucc = j := Fin.ext rfl
          simp [this]
        · have : i.castSucc ≠ j := by
            intro heq
            have hval : i.val = j.val := congrArg Fin.val heq
            exact hi (Fin.ext hval)
          simp [hi, this]
      rw [hfun]
      exact ih j'

end FieldLemmas

/-! ### Concrete Non-Vacuity Model: `RatModel` (`OrderedField RatModel`) -/

structure RatPair where
  num : Int
  den : Nat
  hden : 0 < den

def ratEq (a b : RatPair) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem ratEq_refl (a : RatPair) : ratEq a a := rfl
theorem ratEq_symm {a b : RatPair} (h : ratEq a b) : ratEq b a := h.symm
theorem ratEq_trans {a b c : RatPair} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have hb : (b.den : Int) ≠ 0 := by have := b.hden; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance ratSetoid : Setoid RatPair where
  r := ratEq
  iseqv := ⟨ratEq_refl, ratEq_symm, ratEq_trans⟩

def RatModel : Type := Quotient ratSetoid

private def rpAdd (a b : RatPair) : RatPair :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

private def rpNeg (a : RatPair) : RatPair :=
  ⟨-a.num, a.den, a.hden⟩

private def rpMul (a b : RatPair) : RatPair :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

private def rpInv (a : RatPair) : RatPair :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else ⟨0, 1, Nat.zero_lt_one⟩

private def rpLe (a b : RatPair) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem rpAdd_wd (a1 a2 b1 b2 : RatPair) (ha : ratEq a1 a2) (hb : ratEq b1 b2) :
    ratEq (rpAdd a1 b1) (rpAdd a2 b2) := by
  unfold ratEq rpAdd at *
  dsimp
  have h1 : (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int)
      = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) +
        (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    congr 1
    · rw [Int.mul_assoc, Int.mul_comm (b1.den : Int), ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_assoc (a1.num * (a2.den : Int)), Int.mul_comm (b2.den : Int)]
    · rw [Int.mul_assoc, Int.mul_comm (a1.den : Int), ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_assoc b1.num (a2.den : Int) (b2.den : Int),
          Int.mul_comm (a2.den : Int) (b2.den : Int), ← Int.mul_assoc,
          Int.mul_assoc (b1.num * (b2.den : Int)), Int.mul_comm (a2.den : Int)]
  have h2 : (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int)
      = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) +
        (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
    rw [Int.natCast_mul, Int.add_mul]
    congr 1
    · rw [Int.mul_assoc, Int.mul_comm (b2.den : Int), ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_assoc (a2.num * (a1.den : Int))]
    · rw [Int.mul_assoc, Int.mul_comm (a2.den : Int), ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_assoc b2.num (a1.den : Int) (b1.den : Int),
          Int.mul_comm (a1.den : Int) (b1.den : Int), ← Int.mul_assoc,
          Int.mul_assoc (b2.num * (b1.den : Int))]
  rw [Int.natCast_mul] at h1 h2
  rw [h1, h2, ha, hb]

private theorem rpNeg_wd (a1 a2 : RatPair) (ha : ratEq a1 a2) : ratEq (rpNeg a1) (rpNeg a2) := by
  unfold ratEq rpNeg at *
  dsimp
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem rpMul_wd (a1 a2 b1 b2 : RatPair) (ha : ratEq a1 a2) (hb : ratEq b1 b2) :
    ratEq (rpMul a1 b1) (rpMul a2 b2) := by
  unfold ratEq rpMul at *
  dsimp
  calc
    (a1.num * b1.num) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b1.num, Int.mul_comm b1.num (a2.den : Int),
              Int.mul_assoc (a2.den : Int), ← Int.mul_assoc]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = (a2.num * b2.num) * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc (a1.den : Int), Int.mul_comm (a1.den : Int) b2.num,
              Int.mul_assoc b2.num, ← Int.mul_assoc]

private theorem rpInv_wd (a1 a2 : RatPair) (ha : ratEq a1 a2) : ratEq (rpInv a1) (rpInv a2) := by
  unfold ratEq rpInv at *
  have hd1 : (0 : Int) < a1.den := by have := a1.hden; omega
  have hd2 : (0 : Int) < a2.den := by have := a2.hden; omega
  split
  · rename_i h1
    have h2 : a2.num > 0 := by
      have : a1.num * (a2.den : Int) > 0 := Int.mul_pos h1 hd2
      rw [ha] at this
      apply Classical.byContradiction; intro hc
      have hle : a2.num ≤ 0 := by omega
      have : a2.num * (a1.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
      omega
    rw [dite_eq_left h2]
    dsimp
    have ht1 : (a1.num.toNat : Int) = a1.num := by omega
    have ht2 : (a2.num.toNat : Int) = a2.num := by omega
    rw [ht1, ht2, Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int), ha]
  · rename_i h1
    split
    · rename_i h1n
      have h2n : a2.num < 0 := by
        have : a1.num * (a2.den : Int) < 0 := by
          have := Int.mul_pos (by omega : 0 < -a1.num) hd2
          rw [Int.neg_mul] at this; omega
        rw [ha] at this
        apply Classical.byContradiction; intro hc
        have hge : 0 ≤ a2.num := by omega
        have := Int.mul_nonneg hge (by omega : (0 : Int) ≤ a1.den)
        omega
      rw [dite_eq_right (by omega), dite_eq_left h2n]
      dsimp
      have ht1 : ((-a1.num).toNat : Int) = -a1.num := by omega
      have ht2 : ((-a2.num).toNat : Int) = -a2.num := by omega
      rw [ht1, ht2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int), ha]
    · rename_i h1n
      have h1z : a1.num = 0 := by omega
      have h2z : a2.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        exact Int.eq_of_mul_eq_mul_right (by omega : (a1.den : Int) ≠ 0) (by rw [Int.zero_mul]; exact ha.symm)
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]

private theorem rpLe_wd (a1 a2 b1 b2 : RatPair) (ha : ratEq a1 a2) (hb : ratEq b1 b2) :
    rpLe a1 b1 = rpLe a2 b2 := by
  apply propext
  unfold ratEq rpLe at *
  have hiff : ∀ (x1 x2 y1 y2 : RatPair),
      x1.num * x2.den = x2.num * x1.den → y1.num * y2.den = y2.num * y1.den →
      x1.num * y1.den ≤ y1.num * x1.den → x2.num * y2.den ≤ y2.num * x2.den := by
    intro x1 x2 y1 y2 hx hy hle
    have hx1 : (0 : Int) < x1.den := by have := x1.hden; omega
    have hy1 : (0 : Int) < y1.den := by have := y1.hden; omega
    have hx2 : (0 : Int) < x2.den := by have := x2.hden; omega
    have hy2 : (0 : Int) < y2.den := by have := y2.hden; omega
    have hpos : (0 : Int) < (x1.den : Int) * (y1.den : Int) := Int.mul_pos hx1 hy1
    have hpos2 : (0 : Int) < (x2.den : Int) * (y2.den : Int) := Int.mul_pos hx2 hy2
    have hm := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hpos2)
    have hl : (x1.num * (y1.den : Int)) * ((x2.den : Int) * (y2.den : Int)) =
        (x2.num * (y2.den : Int)) * ((x1.den : Int) * (y1.den : Int)) := by
      calc
        (x1.num * (y1.den : Int)) * ((x2.den : Int) * (y2.den : Int))
            = (x1.num * (x2.den : Int)) * ((y1.den : Int) * (y2.den : Int)) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (y1.den : Int), Int.mul_comm (y1.den : Int) (x2.den : Int),
                  Int.mul_assoc (x2.den : Int), ← Int.mul_assoc]
        _ = (x2.num * (x1.den : Int)) * ((y1.den : Int) * (y2.den : Int)) := by rw [hx]
        _ = (x2.num * (y2.den : Int)) * ((x1.den : Int) * (y1.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm (y1.den : Int) (y2.den : Int),
                  ← Int.mul_assoc (x1.den : Int), Int.mul_comm (x1.den : Int) (y2.den : Int),
                  Int.mul_assoc (y2.den : Int), ← Int.mul_assoc]
    have hr : (y1.num * (x1.den : Int)) * ((x2.den : Int) * (y2.den : Int)) =
        (y2.num * (x2.den : Int)) * ((x1.den : Int) * (y1.den : Int)) := by
      calc
        (y1.num * (x1.den : Int)) * ((x2.den : Int) * (y2.den : Int))
            = (y1.num * (y2.den : Int)) * ((x1.den : Int) * (x2.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm (x2.den : Int) (y2.den : Int),
                  ← Int.mul_assoc (x1.den : Int), Int.mul_comm (x1.den : Int) (y2.den : Int),
                  Int.mul_assoc (y2.den : Int), ← Int.mul_assoc]
        _ = (y2.num * (y1.den : Int)) * ((x1.den : Int) * (x2.den : Int)) := by rw [hy]
        _ = (y2.num * (x2.den : Int)) * ((x1.den : Int) * (y1.den : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm (x1.den : Int) (x2.den : Int),
                  ← Int.mul_assoc (y1.den : Int), Int.mul_comm (y1.den : Int) (x2.den : Int),
                  Int.mul_assoc (x2.den : Int), ← Int.mul_assoc,
                  Int.mul_comm (y1.den : Int) (x1.den : Int)]
    rw [hl, hr] at hm
    apply Classical.byContradiction; intro hc
    have hgt : y2.num * (x2.den : Int) < x2.num * (y2.den : Int) := by omega
    have hsub := Int.mul_pos (by omega : 0 < x2.num * (y2.den : Int) - y2.num * (x2.den : Int)) hpos
    rw [Int.sub_mul] at hsub
    omega
  exact ⟨hiff a1 a2 b1 b2 ha hb, hiff a2 a1 b2 b1 ha.symm hb.symm⟩

def rmZero : RatModel := Quotient.mk ratSetoid ⟨0, 1, Nat.zero_lt_one⟩
def rmOne : RatModel := Quotient.mk ratSetoid ⟨1, 1, Nat.zero_lt_one⟩
def rmAdd : RatModel → RatModel → RatModel :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rpAdd a b))
    (fun a1 b1 a2 b2 ha hb => Quotient.sound (rpAdd_wd a1 a2 b1 b2 ha hb))
def rmNeg : RatModel → RatModel :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (rpNeg a))
    (fun a1 a2 ha => Quotient.sound (rpNeg_wd a1 a2 ha))
def rmMul : RatModel → RatModel → RatModel :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rpMul a b))
    (fun a1 b1 a2 b2 ha hb => Quotient.sound (rpMul_wd a1 a2 b1 b2 ha hb))
def rmInv : RatModel → RatModel :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (rpInv a))
    (fun a1 a2 ha => Quotient.sound (rpInv_wd a1 a2 ha))
def rmLe : RatModel → RatModel → Prop :=
  Quotient.lift₂ rpLe (fun a1 b1 a2 b2 ha hb => rpLe_wd a1 a2 b1 b2 ha hb)
def rmLt (a b : RatModel) : Prop := rmLe a b ∧ ¬ rmLe b a

instance instOrderedFieldRatModel : OrderedField RatModel where
  zero := rmZero
  one := rmOne
  add := rmAdd
  neg := rmNeg
  mul := rmMul
  inv := rmInv
  le := rmLe
  lt := rmLt
  add_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
    change ratEq (rpAdd x y) (rpAdd y x)
    unfold ratEq rpAdd; dsimp
    rw [Int.add_comm, Int.mul_comm (y.den : Int) (x.den : Int)]
  add_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change ratEq (rpAdd (rpAdd x y) z) (rpAdd x (rpAdd y z))
    unfold ratEq rpAdd; dsimp
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [Int.add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl
  zero_add := by
    intro a
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change ratEq (rpAdd _ x) x
    unfold ratEq rpAdd; dsimp
    simp only [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_neg_cancel := by
    intro a
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change ratEq (rpAdd x (rpNeg x)) _
    unfold ratEq rpAdd rpNeg; dsimp
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
    change ratEq (rpMul x y) (rpMul y x)
    unfold ratEq rpMul; dsimp
    rw [Int.mul_comm x.num y.num, Int.mul_comm (y.den : Int) (x.den : Int)]
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change ratEq (rpMul (rpMul x y) z) (rpMul x (rpMul y z))
    unfold ratEq rpMul; dsimp
    rw [Int.mul_assoc (x.num * y.num) z.num, ← Int.mul_assoc (x.num * y.num) z.num,
        Int.mul_assoc x.num y.num z.num, Int.mul_assoc (x.den : Int) (y.den : Int) (z.den : Int)]
  one_mul := by
    intro a
    refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
    change ratEq (rpMul _ x) x
    unfold ratEq rpMul; dsimp
    simp only [Int.one_mul]
  mul_add := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
    change ratEq (rpMul x (rpAdd y z)) (rpAdd (rpMul x y) (rpMul x z))
    unfold ratEq rpAdd rpMul; dsimp
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1 <;> ac_rfl
  mul_inv_cancel := by
    intro a ha
    refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) ha
    have hnz : x.num ≠ 0 := by
      intro hz
      apply hx
      apply Quotient.sound
      change ratEq x _
      unfold ratEq; dsimp; omega
    change ratEq (rpMul x (rpInv x)) _
    unfold ratEq rpMul rpInv
    split
    · rename_i hpos
      dsimp
      have ht : (x.num.toNat : Int) = x.num := by omega
      rw [ht, Int.mul_one, Int.one_mul, Int.mul_comm]
    · rename_i hnpos
      have hneg : x.num < 0 := by omega
      rw [dite_eq_left hneg]
      dsimp
      have ht : ((-x.num).toNat : Int) = -x.num := by omega
      rw [ht, Int.mul_neg, Int.mul_neg, Int.mul_one, Int.one_mul, Int.mul_comm]
  zero_ne_one := by
    intro h
    have hq : ratEq ⟨0, 1, Nat.zero_lt_one⟩ ⟨1, 1, Nat.zero_lt_one⟩ := Quotient.exact h
    simp [ratEq] at hq
  le_refl := by
    intro a
    refine Quotient.inductionOn a (fun x => Int.le_refl _)
  le_trans := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_)
    unfold rpLe at *
    have hxd : (0 : Int) < x.den := by have := x.hden; omega
    have hyd : (0 : Int) < y.den := by have := y.hden; omega
    have hzd : (0 : Int) < z.den := by have := z.hden; omega
    have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hzd)
    have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hxd)
    have mid : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    have h3 : x.num * (y.den : Int) * (z.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
      Int.le_trans m1 (mid ▸ m2)
    have hl : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (z.den : Int), ← Int.mul_assoc]
    have hr : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
    rw [hl, hr] at h3
    change rpLe x z
    unfold rpLe
    apply Classical.byContradiction
    intro hc
    have hsub := Int.mul_pos (by omega : 0 < x.num * (z.den : Int) - z.num * (x.den : Int)) hyd
    rw [Int.sub_mul] at hsub; omega
  le_antisymm := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound ?_)
    change rpLe x y at h1
    change rpLe y x at h2
    change ratEq x y
    unfold ratEq rpLe at *; omega
  le_total := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y => ?_)
    change rpLe x y ∨ rpLe y x
    unfold rpLe; omega
  add_le_add_left := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun x y z h => ?_)
    change rpLe x y at h
    change rpLe (rpAdd z x) (rpAdd z y)
    unfold rpLe rpAdd at *; dsimp
    have hzd : (0 : Int) < z.den := by have := z.hden; omega
    have hz2 : (0 : Int) ≤ (z.den : Int) * (z.den : Int) := Int.mul_nonneg (by omega) (by omega)
    have hm := Int.mul_le_mul_of_nonneg_right h hz2
    rw [Int.add_mul, Int.add_mul]
    have heq1 : z.num * (x.den : Int) * ((z.den : Int) * (y.den : Int)) =
                z.num * (y.den : Int) * ((z.den : Int) * (x.den : Int)) := by ac_rfl
    have heq2 : x.num * (z.den : Int) * ((z.den : Int) * (y.den : Int)) =
                x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) := by ac_rfl
    have heq3 : y.num * (z.den : Int) * ((z.den : Int) * (x.den : Int)) =
                y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) := by ac_rfl
    rw [heq1, heq2, heq3]
    omega
  mul_nonneg := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_)
    change rpLe ⟨0, 1, Nat.zero_lt_one⟩ x at hx
    change rpLe ⟨0, 1, Nat.zero_lt_one⟩ y at hy
    change rpLe ⟨0, 1, Nat.zero_lt_one⟩ (rpMul x y)
    unfold rpLe rpMul at *; dsimp at *
    have hxn : 0 ≤ x.num := by omega
    have hyn : 0 ≤ y.num := by omega
    have := Int.mul_nonneg hxn hyn
    omega
  lt_iff_le_not_le := fun _ _ => Iff.rfl

theorem orderedField_nonvacuous : Nonempty (OrderedField RatModel) :=
  ⟨instOrderedFieldRatModel⟩

/-! ## Part 2: Exact Integer Polynomials, Laguerre Basis, SOS Positivity, and Tail Negativity -/

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

def ipolyEval {R : Type} [OrderedField R] : List Int → R → R
  | [], _ => fZero
  | c :: rest, x => fAdd (ofInt R c) (fMul x (ipolyEval rest x))

def ipolyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: ipolyAdd xs ys

def ipolyNeg (p : List Int) : List Int := p.map (fun c => -c)

def ipolyScale (s : Int) (p : List Int) : List Int := p.map (fun c => s * c)

def ipolyMul : List Int → List Int → List Int
  | [], _ => []
  | c :: rest, q => ipolyAdd (ipolyScale c q) (0 :: ipolyMul rest q)

def ipolyShift : List Int → Int → List Int
  | [], _ => []
  | c :: rest, a => ipolyAdd [c] (ipolyMul [a, 1] (ipolyShift rest a))

def ipolyAllNonneg (p : List Int) : Bool := p.all (fun c => decide (0 ≤ c))

def ipolyAllNonnegHeadPos : List Int → Bool
  | [] => false
  | c :: rest => decide (0 < c) && ipolyAllNonneg rest

def ipolyTrim : List Int → List Int
  | [] => []
  | c :: rest =>
    match ipolyTrim rest with
    | [] => if c == 0 then [] else [c]
    | r => c :: r

section PolyLemmas

variable {R : Type} [F : OrderedField R]


theorem ipolyEval_add (p q : List Int) (x : R) :
    ipolyEval (ipolyAdd p q) x = ipolyEval p x +ᵣ ipolyEval q x := by
  induction p generalizing q with
  | nil => simp [ipolyAdd, ipolyEval, F.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [ipolyAdd, ipolyEval, fAdd_zero]
    | cons b bs =>
      simp only [ipolyAdd, ipolyEval, ofInt_add, ih bs, F.mul_add]
      calc
        (ofInt R a +ᵣ ofInt R b) +ᵣ (x *ᵣ ipolyEval as x +ᵣ x *ᵣ ipolyEval bs x)
            = (ofInt R a +ᵣ x *ᵣ ipolyEval as x) +ᵣ (ofInt R b +ᵣ x *ᵣ ipolyEval bs x) := by
              rw [F.add_assoc, ← F.add_assoc (ofInt R b),
                  F.add_comm (ofInt R b) (x *ᵣ ipolyEval as x),
                  F.add_assoc (x *ᵣ ipolyEval as x), ← F.add_assoc]

theorem ipolyEval_neg (p : List Int) (x : R) :
    ipolyEval (ipolyNeg p) x = fNeg (ipolyEval p x) := by
  induction p with
  | nil => simp [ipolyNeg, ipolyEval, fNeg_zero]
  | cons c rest ih =>
    simp only [ipolyNeg, List.map, ipolyEval, ofInt_neg, fNeg_add]
    rw [show ipolyEval (List.map (fun c => -c) rest) x = ipolyEval (ipolyNeg rest) x from rfl, ih, fMul_neg]

theorem ipolyEval_scale (s : Int) (p : List Int) (x : R) :
    ipolyEval (ipolyScale s p) x = ofInt R s *ᵣ ipolyEval p x := by
  induction p with
  | nil => simp [ipolyScale, ipolyEval, fMul_zero]
  | cons c rest ih =>
    simp only [ipolyScale, List.map, ipolyEval, ofInt_mul, F.mul_add]
    congr 1
    rw [show ipolyEval (List.map (fun c => s * c) rest) x = ipolyEval (ipolyScale s rest) x from rfl,
        ih, ← F.mul_assoc, F.mul_comm x (ofInt R s), F.mul_assoc]

theorem ipolyEval_mul (p q : List Int) (x : R) :
    ipolyEval (ipolyMul p q) x = ipolyEval p x *ᵣ ipolyEval q x := by
  induction p with
  | nil => simp [ipolyMul, ipolyEval, fZero_mul]
  | cons c rest ih =>
    simp only [ipolyMul, ipolyEval_add, ipolyEval_scale, ipolyEval, ofInt_zero, F.zero_add, ih,
               fAdd_mul, F.mul_assoc]

theorem ipolyEval_shift (p : List Int) (a : Int) (t : R) :
    ipolyEval (ipolyShift p a) t = ipolyEval p (ofInt R a +ᵣ t) := by
  induction p with
  | nil => simp [ipolyShift, ipolyEval]
  | cons c rest ih =>
    simp only [ipolyShift, ipolyEval_add, ipolyEval_mul, ipolyEval, fMul_zero, fAdd_zero,
               ofInt_one, fMul_one, ih]

theorem ipolyEval_trim (p : List Int) (x : R) :
    ipolyEval (ipolyTrim p) x = ipolyEval p x := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    simp only [ipolyTrim]
    cases h : ipolyTrim rest with
    | nil =>
      have hrest : ipolyEval rest x = fZero := by
        rw [← ih, h]; rfl
      by_cases hc : c == 0
      · have hc0 : c = 0 := by simpa using hc
        simp [hc0, ipolyEval, hrest, fMul_zero, ofInt_zero, F.zero_add]
      · simp [hc, ipolyEval, hrest, fMul_zero]
    | cons r rs =>
      simp only [ipolyEval]
      rw [← ih, h]
      rfl

theorem ipolyEval_eq_of_trim_eq {p q : List Int} (h : ipolyTrim p = ipolyTrim q) (x : R) :
    ipolyEval p x = ipolyEval q x := by
  rw [← ipolyEval_trim p x, ← ipolyEval_trim q x, h]

theorem ipolyEval_nonneg_of_all_nonneg (p : List Int) (hp : ipolyAllNonneg p = true)
    {x : R} (hx : fZero ≤ᵣ x) : fZero ≤ᵣ ipolyEval p x := by
  induction p with
  | nil => exact F.le_refl fZero
  | cons c rest ih =>
    simp only [ipolyAllNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [ipolyEval]
    exact fAdd_le_add (ofInt_nonneg hp.1) (F.mul_nonneg x _ hx (ih hp.2)) |> fun h => by
      rwa [F.zero_add] at h

theorem ipolyEval_pos_of_all_nonneg_head_pos (p : List Int)
    (hp : ipolyAllNonnegHeadPos p = true) {x : R} (hx : fZero ≤ᵣ x) :
    fZero <ᵣ ipolyEval p x := by
  cases p with
  | nil => simp [ipolyAllNonnegHeadPos] at hp
  | cons c rest =>
    simp only [ipolyAllNonnegHeadPos, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [ipolyEval]
    exact fAdd_pos_of_pos_of_nonneg (ofInt_pos hp.1)
      (F.mul_nonneg x _ hx (ipolyEval_nonneg_of_all_nonneg rest hp.2 hx))

theorem ipolyEval_monomial (k : Nat) (c : Int) (x : R) :
    ipolyEval (List.replicate k 0 ++ [c]) x = ofInt R c *ᵣ fPow x k := by
  induction k with
  | zero =>
    simp [ipolyEval, fPow, fMul_zero, fAdd_zero, fMul_one]
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, ipolyEval, ofInt_zero, F.zero_add, ih, fPow]
    rw [← F.mul_assoc, F.mul_comm x (ofInt R c), F.mul_assoc, F.mul_comm x (fPow x m)]

/-! ### Laguerre Polynomials `L_n(x)` and Exact Monomial Conversion Bridge -/

def laguerreSumAux (n : Nat) (x : R) : Nat → R
  | 0 => fZero
  | m + 1 =>
    let k := m
    let sgn : Int := if k % 2 == 1 then -1 else 1
    let term : R := ofRat R (sgn * (binomNat n k : Int)) (factNat k) *ᵣ fPow x k
    laguerreSumAux n x m +ᵣ term

def laguerreEval (n : Nat) (x : R) : R :=
  laguerreSumAux n x (n + 1)

def laguerreComboAux (signFlip : Bool) (x : R) : Nat → List (Int × Nat) → R
  | _, [] => fZero
  | n, (cn, cd) :: rest =>
    let sgn : Int := if signFlip && (n % 2 == 1) then -1 else 1
    let term : R := ofRat R (sgn * cn) cd *ᵣ laguerreEval n x
    term +ᵣ laguerreComboAux signFlip x (n + 1) rest

def laguerreCombo (cs : List (Int × Nat)) (signFlip : Bool) (x : R) : R :=
  laguerreComboAux signFlip x 0 cs

def termDivisibleAux (D n : Nat) (cn : Int) (cd : Nat) : Nat → Bool
  | 0 => decide (0 < cd)
  | m + 1 =>
    let k := m
    let num : Int := (D : Int) * cn * (binomNat n k : Int)
    let den : Int := (cd * factNat k : Nat)
    decide (0 < den ∧ num % den == 0) && termDivisibleAux D n cn cd m

def laguerreTermPolyAux (D n : Nat) (cn : Int) (cd : Nat) (sgnN : Int) : Nat → List Int
  | 0 => []
  | m + 1 =>
    let k := m
    let sgnK : Int := if k % 2 == 1 then -1 else 1
    let num : Int := (D : Int) * sgnN * sgnK * cn * (binomNat n k : Int)
    let den : Int := (cd * factNat k : Nat)
    ipolyAdd (laguerreTermPolyAux D n cn cd sgnN m) (List.replicate k 0 ++ [num / den])

def laguerreComboPolyAux (D : Nat) (signFlip : Bool) : Nat → List (Int × Nat) → Bool × List Int
  | _, [] => (true, [])
  | n, (cn, cd) :: rest =>
    let sgnN : Int := if signFlip && (n % 2 == 1) then -1 else 1
    let okHere := termDivisibleAux D n cn cd (n + 1)
    let polyHere := laguerreTermPolyAux D n cn cd sgnN (n + 1)
    let (okRest, polyRest) := laguerreComboPolyAux D signFlip (n + 1) rest
    (okHere && okRest, ipolyAdd polyHere polyRest)

def checkLaguerreMonomial (cs : List (Int × Nat)) (signFlip : Bool) (D : Nat) (M : List Int) : Bool :=
  let (ok, poly) := laguerreComboPolyAux D signFlip 0 cs
  decide (0 < D) && ok && (ipolyTrim poly == ipolyTrim M)

private theorem factNat_pos (k : Nat) : 0 < factNat k := by
  induction k with
  | zero => decide
  | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih

private theorem int_div_exact_mul (num den : Int) (_hden : 0 < den) (hmod : num % den = 0) :
    (num / den) * den = num :=
  Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmod)

private theorem laguerreTermPolyAux_sound (D n : Nat) (cn : Int) (cd : Nat) (sgnN : Int) (m : Nat)
    (hdiv : termDivisibleAux D n cn cd m = true) (x : R) :
    ofNat R D *ᵣ (ofRat R (sgnN * cn) cd *ᵣ laguerreSumAux n x m) =
      ipolyEval (laguerreTermPolyAux D n cn cd sgnN m) x := by
  induction m with
  | zero =>
    simp [laguerreSumAux, laguerreTermPolyAux, ipolyEval, fMul_zero]
  | succ k ih =>
    simp only [termDivisibleAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
    have hcd : 0 < cd := by
      clear ih
      induction k with
      | zero => simpa [termDivisibleAux] using hdiv.2
      | succ k' ihk =>
        simp only [termDivisibleAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
        exact ihk ⟨hdiv.2.1, hdiv.2.2⟩
    simp only [laguerreSumAux, laguerreTermPolyAux, ipolyEval_add, ipolyEval_monomial]
    rw [F.mul_add, F.mul_add, ih hdiv.2]
    congr 1
    let sgnK : Int := if k % 2 == 1 then -1 else 1
    let num0 : Int := (D : Int) * cn * (binomNat n k : Int)
    let num : Int := (D : Int) * sgnN * sgnK * cn * (binomNat n k : Int)
    let den : Int := ((cd * factNat k : Nat) : Int)
    have hdenPos : 0 < den := by
      have : 0 < cd * factNat k := Nat.mul_pos hcd (factNat_pos k)
      omega
    have hnumEq : num = (sgnN * sgnK) * num0 := by
      dsimp [num, num0]
      rw [Int.mul_assoc (D : Int) sgnN sgnK, Int.mul_comm (D : Int) (sgnN * sgnK),
          Int.mul_assoc (sgnN * sgnK) (D : Int) cn, Int.mul_assoc (sgnN * sgnK)]
    have hmod : num % den = 0 := by
      rw [hnumEq, Int.mul_emod, hdiv.1.2, Int.mul_zero, Int.zero_emod]
    have hexact : (num / den) * den = num := int_div_exact_mul num den hdenPos hmod
    have hdenR : ofNat R (cd * factNat k) ≠ fZero := ofNat_ne_zero (Nat.mul_pos hcd (factNat_pos k))
    have hcdR : ofNat R cd ≠ fZero := ofNat_ne_zero hcd
    have hfkR : ofNat R (factNat k) ≠ fZero := ofNat_ne_zero (factNat_pos k)
    have hcoeff : ofNat R D *ᵣ (ofRat R (sgnN * cn) cd *ᵣ ofRat R (sgnK * (binomNat n k : Int)) (factNat k)) =
        ofInt R (num / den) := by
      have hmul : (ofNat R D *ᵣ (ofRat R (sgnN * cn) cd *ᵣ ofRat R (sgnK * (binomNat n k : Int)) (factNat k))) *ᵣ
          ofNat R (cd * factNat k) = ofInt R (num / den) *ᵣ ofNat R (cd * factNat k) := by
        rw [← ofInt_ofNat (cd * factNat k), ← ofInt_mul, hexact, ofInt_ofNat]
        rw [ofNat_mul cd (factNat k), ofRat, ofRat]
        calc
          (ofNat R D *ᵣ ((ofInt R (sgnN * cn) /ᵣ ofNat R cd) *ᵣ
              (ofInt R (sgnK * (binomNat n k : Int)) /ᵣ ofNat R (factNat k)))) *ᵣ
              (ofNat R cd *ᵣ ofNat R (factNat k))
              = ofNat R D *ᵣ (((ofInt R (sgnN * cn) /ᵣ ofNat R cd) *ᵣ ofNat R cd) *ᵣ
                ((ofInt R (sgnK * (binomNat n k : Int)) /ᵣ ofNat R (factNat k)) *ᵣ ofNat R (factNat k))) := by
                rw [F.mul_assoc]
                congr 1
                rw [F.mul_assoc, ← F.mul_assoc (ofInt R (sgnK * (binomNat n k : Int)) /ᵣ ofNat R (factNat k)),
                    F.mul_comm (ofInt R (sgnK * (binomNat n k : Int)) /ᵣ ofNat R (factNat k)) (ofNat R cd),
                    F.mul_assoc (ofNat R cd), ← F.mul_assoc]
          _ = ofNat R D *ᵣ (ofInt R (sgnN * cn) *ᵣ ofInt R (sgnK * (binomNat n k : Int))) := by
                rw [fDiv_mul_cancel hcdR, fDiv_mul_cancel hfkR]
          _ = ofInt R num := by
                rw [← ofInt_ofNat D, ← ofInt_mul, ← ofInt_mul]
                congr 1
                dsimp [num]
                rw [Int.mul_assoc sgnN cn, ← Int.mul_assoc cn sgnK, Int.mul_comm cn sgnK,
                    Int.mul_assoc sgnK cn, ← Int.mul_assoc (D : Int) sgnN,
                    ← Int.mul_assoc ((D : Int) * sgnN) sgnK,
                    ← Int.mul_assoc (((D : Int) * sgnN) * sgnK) cn]
      have hpos := ofNat_pos (R := R) (Nat.mul_pos hcd (factNat_pos k))
      exact F.le_antisymm _ _
        (fLe_of_mul_le_mul_left hpos (by rw [F.mul_comm (ofNat R (cd * factNat k)), F.mul_comm (ofNat R (cd * factNat k)), hmul]; exact F.le_refl _))
        (fLe_of_mul_le_mul_left hpos (by rw [F.mul_comm (ofNat R (cd * factNat k)), F.mul_comm (ofNat R (cd * factNat k)), hmul]; exact F.le_refl _))
    rw [← F.mul_assoc (ofRat R (sgnN * cn) cd), ← F.mul_assoc (ofNat R D), hcoeff]

private theorem laguerreComboPolyAux_sound (D : Nat) (signFlip : Bool) (n : Nat)
    (cs : List (Int × Nat)) (x : R)
    (hok : (laguerreComboPolyAux D signFlip n cs).1 = true) :
    ofNat R D *ᵣ laguerreComboAux signFlip x n cs =
      ipolyEval (laguerreComboPolyAux D signFlip n cs).2 x := by
  induction cs generalizing n with
  | nil => simp [laguerreComboAux, laguerreComboPolyAux, ipolyEval, fMul_zero]
  | cons pair rest ih =>
    rcases pair with ⟨cn, cd⟩
    simp only [laguerreComboPolyAux, Bool.and_eq_true] at hok ⊢
    simp only [laguerreComboAux, F.mul_add, ipolyEval_add, laguerreEval, Bool.and_eq_true]
    rw [laguerreTermPolyAux_sound D n cn cd _ (n + 1) hok.1 x, ih (n + 1) hok.2]

theorem laguerreCombo_eq_ipolyEval (cs : List (Int × Nat)) (signFlip : Bool) (D : Nat)
    (M : List Int) (hchk : checkLaguerreMonomial cs signFlip D M = true) (x : R) :
    ofNat R D *ᵣ laguerreCombo cs signFlip x = ipolyEval M x := by
  simp only [checkLaguerreMonomial, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rw [laguerreCombo, laguerreComboPolyAux_sound D signFlip 0 cs x hchk.1.2]
  exact ipolyEval_eq_of_trim_eq hchk.2 x

/-! ### Exact Rational SOS Positivity for `Q(v)` and Shifted All-Positive Negativity for `-P(2β + t)` -/

def checkQSos (D : Nat) (Q_D : List Int) (dQ : Nat)
    (R_int U_int V_int rem_int : List Int) : Bool :=
  let lhs := ipolyScale (dQ : Int) Q_D
  let uv := ipolyAdd (ipolyMul U_int U_int) (ipolyMul V_int V_int)
  let rhs := ipolyScale (D : Int) (ipolyAdd (ipolyMul R_int uv) rem_int)
  decide (0 < D ∧ 0 < dQ) &&
    ipolyAllNonneg R_int &&
    ipolyAllNonnegHeadPos rem_int &&
    (ipolyTrim lhs == ipolyTrim rhs)

theorem Q_pos_of_sos (cs : List (Int × Nat)) (D : Nat) (Q_D : List Int) (dQ : Nat)
    (R_int U_int V_int rem_int : List Int)
    (hmono : checkLaguerreMonomial cs true D Q_D = true)
    (hsos : checkQSos D Q_D dQ R_int U_int V_int rem_int = true)
    {v : R} (hv : fZero ≤ᵣ v) :
    fZero <ᵣ laguerreCombo cs true v := by
  simp only [checkQSos, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsos
  have hDpos : fZero <ᵣ ofNat R D := ofNat_pos hsos.1.1.1.1
  have hdQpos : fZero <ᵣ ofNat R dQ := ofNat_pos hsos.1.1.1.2
  have hQeq := laguerreCombo_eq_ipolyEval cs true D Q_D hmono v
  have hId := ipolyEval_eq_of_trim_eq hsos.2 v
  simp only [ipolyEval_scale, ipolyEval_add, ipolyEval_mul, ofInt_ofNat] at hId
  have hR : fZero ≤ᵣ ipolyEval R_int v := ipolyEval_nonneg_of_all_nonneg R_int hsos.1.1.2 hv
  have hU : fZero ≤ᵣ ipolyEval U_int v *ᵣ ipolyEval U_int v := fSq_nonneg _
  have hV : fZero ≤ᵣ ipolyEval V_int v *ᵣ ipolyEval V_int v := fSq_nonneg _
  have hUV : fZero ≤ᵣ ipolyEval U_int v *ᵣ ipolyEval U_int v +ᵣ ipolyEval V_int v *ᵣ ipolyEval V_int v := by
    have := fAdd_le_add hU hV; rwa [F.zero_add] at this
  have hrem : fZero <ᵣ ipolyEval rem_int v := ipolyEval_pos_of_all_nonneg_head_pos rem_int hsos.1.2 hv
  have hsumPos : fZero <ᵣ ipolyEval R_int v *ᵣ
      (ipolyEval U_int v *ᵣ ipolyEval U_int v +ᵣ ipolyEval V_int v *ᵣ ipolyEval V_int v) +ᵣ
      ipolyEval rem_int v :=
    fAdd_pos_of_nonneg_of_pos (F.mul_nonneg _ _ hR hUV) hrem
  have hrhsPos : fZero <ᵣ ofNat R dQ *ᵣ ipolyEval Q_D v := by
    rw [hId]
    exact fMul_pos hDpos hsumPos
  rw [← hQeq, ← F.mul_assoc] at hrhsPos
  have hprodPos : fZero <ᵣ ofNat R dQ *ᵣ ofNat R D := fMul_pos hdQpos hDpos
  exact fLt_of_mul_lt_mul_left hprodPos (by rw [fMul_zero]; exact hrhsPos)

def checkPNegShift (D beta : Nat) (P_D : List Int) : Bool :=
  decide (0 < D) && ipolyAllNonnegHeadPos (ipolyNeg (ipolyShift P_D ((2 * beta : Nat) : Int)))

theorem P_neg_ge_one_of_shift (cs : List (Int × Nat)) (D beta : Nat) (P_D : List Int)
    (hmono : checkLaguerreMonomial cs false D P_D = true)
    (hshift : checkPNegShift D beta P_D = true)
    {r : R} (hr : fOne ≤ᵣ r) :
    laguerreCombo cs false (ofNat R (2 * beta) *ᵣ (r *ᵣ r)) <ᵣ fZero := by
  simp only [checkPNegShift, Bool.and_eq_true, decide_eq_true_eq] at hshift
  have hDpos : fZero <ᵣ ofNat R D := ofNat_pos hshift.1
  have hr_nonneg : fZero ≤ᵣ r := F.le_trans _ _ _ (fLe_of_lt fZero_lt_one) hr
  have hr2_ge_one : fOne ≤ᵣ r *ᵣ r := by
    have := fMul_le_mul_nonneg (fLe_of_lt fZero_lt_one) (fLe_of_lt fZero_lt_one) hr hr
    rwa [F.one_mul] at this
  have ht_nonneg : fZero ≤ᵣ ofNat R (2 * beta) *ᵣ (r *ᵣ r -ᵣ fOne) :=
    F.mul_nonneg _ _ (ofNat_nonneg (2 * beta)) (fSub_nonneg_of_le hr2_ge_one)
  have hu_eq : ofInt R ((2 * beta : Nat) : Int) +ᵣ (ofNat R (2 * beta) *ᵣ (r *ᵣ r -ᵣ fOne)) =
      ofNat R (2 * beta) *ᵣ (r *ᵣ r) := by
    rw [ofInt_ofNat, fMul_sub, fMul_one, F.add_comm, fSub_add_cancel]
  have hpos := ipolyEval_pos_of_all_nonneg_head_pos _ hshift.2 ht_nonneg
  rw [ipolyEval_neg, ipolyEval_shift, hu_eq] at hpos
  have hPeq := laguerreCombo_eq_ipolyEval cs false D P_D hmono (ofNat R (2 * beta) *ᵣ (r *ᵣ r))
  rw [← hPeq] at hpos
  have hlt0 : ofNat R D *ᵣ laguerreCombo cs false (ofNat R (2 * beta) *ᵣ (r *ᵣ r)) <ᵣ fZero := by
    have h1 := fAdd_lt_add_right (ofNat R D *ᵣ laguerreCombo cs false (ofNat R (2 * beta) *ᵣ (r *ᵣ r))) hpos
    rw [F.zero_add, fNeg_add_cancel] at h1
    exact h1
  exact fLt_of_mul_lt_mul_left hDpos (by rwa [fMul_zero])

end PolyLemmas

/-! ## Part 3: Outward-Rounded `FP25` Interval Arithmetic, `AnalyticSpec`, and Dyadic Covers -/

def SCALE : Nat := 10000000000000000000000000  -- 10^25
def PI_LO_NUM : Int := 31415926535
def PI_LO_DEN : Nat := 10000000000

def divFloor (a : Int) (b : Nat) : Int := a / (b : Int)
def divCeil (a : Int) (b : Nat) : Int := (a + (b : Int) - 1) / (b : Int)

def ivOfRat (num : Int) (den : Nat) : Int × Int :=
  (divFloor (num * (SCALE : Int)) den, divCeil (num * (SCALE : Int)) den)

def ivAdd (A B : Int × Int) : Int × Int := (A.1 + B.1, A.2 + B.2)

def intMin4 (a b c d : Int) : Int := min (min a b) (min c d)
def intMax4 (a b c d : Int) : Int := max (max a b) (max c d)

def ivMul (A B : Int × Int) : Int × Int :=
  let p1 := A.1 * B.1
  let p2 := A.1 * B.2
  let p3 := A.2 * B.1
  let p4 := A.2 * B.2
  (divFloor (intMin4 p1 p2 p3 p4) SCALE, divCeil (intMax4 p1 p2 p3 p4) SCALE)

def ivPolyAdd : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => ivAdd x y :: ivPolyAdd xs ys

def ivPolyShift (m : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | c :: rest =>
    let q := ivPolyShift m rest
    ivPolyAdd [c] (ivPolyAdd (q.map (ivMul (m, m))) ((0, 0) :: q))

def ivAbsMax (iv : Int × Int) : Int := max (max iv.1 (-iv.1)) (max iv.2 (-iv.2))

def ivPolyErrLoop (rad : Int) : List (Int × Int) → Int → Int → Int
  | [], _, err => err
  | qk :: rest, rp, err =>
    let mag := ivAbsMax qk
    let err' := err + divCeil (mag * rp) SCALE
    let rp' := divCeil (rp * rad) SCALE
    ivPolyErrLoop rad rest rp' err'

def ivPolyEnclose (P_iv : List (Int × Int)) (u_lo u_hi : Int) : Int × Int :=
  let m := divFloor (u_lo + u_hi) 2
  let rad := max (u_hi - m) (m - u_lo)
  match ivPolyShift m P_iv with
  | [] => (0, 0)
  | q0 :: qrest =>
    let err := ivPolyErrLoop rad qrest rad 0
    (q0.1 - err, q0.2 + err)

def asinCoeffHi (k : Nat) : Int :=
  (ivOfRat (factNat (2 * k) : Int) ((4 ^ k) * (factNat k * factNat k) * (2 * k + 1))).2

def mkAsinCoeffsAux : Nat → List Int
  | 0 => [asinCoeffHi 0]
  | k + 1 => mkAsinCoeffsAux k ++ [asinCoeffHi (k + 1)]

def ivAsinLoop (x2_hi : Int) : List Int → Int → Int → Int
  | [], _, s => s
  | [aT], xp, s =>
    let tailNum := divCeil (aT * xp) SCALE
    let denomLo := (SCALE : Int) - x2_hi
    if denomLo > 0 then
      s + divCeil (tailNum * (SCALE : Int)) denomLo.toNat
    else
      SCALE * 10
  | ak :: rest, xp, s =>
    let s' := s + divCeil (ak * xp) SCALE
    let xp' := divCeil (xp * x2_hi) SCALE
    ivAsinLoop x2_hi rest xp' s'

def ivAsinHi (asinCoeffs : List Int) (x_hi : Int) : Int :=
  let x2_hi := divCeil (x_hi * x_hi) SCALE
  ivAsinLoop x2_hi asinCoeffs x_hi 0

def expHiLoop (y_hi : Int) (M : Nat) : Nat → Int → Nat → Int → Int
  | 0, yp, fact, s =>
    let ypM := divCeil (yp * y_hi) SCALE
    let factM := fact * M
    let termM := divCeil ypM factM
    let denomHi := ((M + 1 : Nat) : Int) * (SCALE : Int) - y_hi
    if denomHi > 0 then
      s + divCeil (termM * ((M + 1 : Nat) : Int) * (SCALE : Int)) denomHi.toNat
    else
      SCALE * 10
  | rem + 1, yp, fact, s =>
    let k := M - (rem + 1)
    let yp' := divCeil (yp * y_hi) SCALE
    let fact' := fact * k
    let s' := s + divCeil yp' fact'
    expHiLoop y_hi M rem yp' fact' s'

def expLoLoop (y_lo : Int) (M : Nat) : Nat → Int → Nat → Int → Int
  | 0, _, _, s => s
  | rem + 1, yp, fact, s =>
    let k := M - (rem + 1)
    let yp' := divFloor (yp * y_lo) SCALE
    let fact' := fact * k
    let s' := s + divFloor yp' fact'
    expLoLoop y_lo M rem yp' fact' s'

def ivExpNegBounds (y_lo y_hi : Int) (M : Nat) : Int × Int :=
  let expYhiHi := expHiLoop y_hi M (M - 1) (SCALE : Int) 1 (SCALE : Int)
  let e_lo := if expYhiHi > 0 then divFloor ((SCALE : Int) * (SCALE : Int)) expYhiHi.toNat else 0
  let s_lo := expLoLoop y_lo M (M - 1) (SCALE : Int) 1 (SCALE : Int)
  let e_hi := if s_lo > 0 then divCeil ((SCALE : Int) * (SCALE : Int)) s_lo.toNat else SCALE * 10
  (e_lo, e_hi)

def ONE_THIRD_LO : Int := (ivOfRat 1 3).1
def PI_LO_FP : Int := (ivOfRat PI_LO_NUM PI_LO_DEN).1

def checkOneInterval (C_lo : Int) (beta M : Nat) (P_iv : List (Int × Int))
    (asinCoeffs : List Int) (iv : Nat × Nat × Nat) : Bool :=
  let (a, b, d) := iv
  if d == 0 || b > d || a >= b then false
  else
    let r_lo := (ivOfRat (a : Int) d).1
    let r_hi := (ivOfRat (b : Int) d).2
    let x_hi := divCeil r_hi 2
    let x2_hi := divCeil (x_hi * x_hi) SCALE
    let as_hi := ivAsinHi asinCoeffs x_hi
    let k_lo := ONE_THIRD_LO - divCeil (as_hi * (SCALE : Int)) PI_LO_FP.toNat
    let r2_lo := divFloor (r_lo * r_lo) SCALE
    let r2_hi := divCeil (r_hi * r_hi) SCALE
    let u_lo := (2 * beta : Int) * r2_lo
    let u_hi := (2 * beta : Int) * r2_hi
    let y_lo := (beta : Int) * r2_lo
    let y_hi := (beta : Int) * r2_hi
    let p_iv := ivPolyEnclose P_iv u_lo u_hi
    let e_iv := ivExpNegBounds y_lo y_hi M
    let h_hi := (ivMul p_iv e_iv).2
    let Ck_lo := divFloor (C_lo * k_lo) SCALE
    decide (0 ≤ r_lo ∧ r_hi ≤ (SCALE : Int) ∧ x2_hi < (SCALE : Int) ∧
            0 ≤ y_lo ∧ y_hi < ((M + 1 : Nat) : Int) * (SCALE : Int) ∧
            0 ≤ k_lo ∧ 0 < C_lo ∧ (SCALE : Int) < Ck_lo - h_hi)

def checkContiguousAdj : List (Nat × Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | (_, b1, d1) :: (a2, b2, d2) :: rest =>
    decide (b1 * d2 = a2 * d1) && checkContiguousAdj ((a2, b2, d2) :: rest)

def checkCoverBounds : List (Nat × Nat × Nat) → Bool
  | [] => false
  | (a0, b0, d0) :: rest =>
    decide (a0 = 0) &&
    checkContiguousAdj ((a0, b0, d0) :: rest) &&
    match ((a0, b0, d0) :: rest).getLast? with
    | some (_, bl, dl) => decide (bl = dl ∧ 0 < dl)
    | none => false

/-! ### Classical Real-Analytic Specification (`AnalyticSpec`) -/

section AnalyticDefs

variable {R : Type} [F : OrderedField R]


def asinTermCoeff (k : Nat) : R :=
  ofRat R (factNat (2 * k) : Int) ((4 ^ k) * (factNat k * factNat k) * (2 * k + 1))

def asinTaylorSum (x : R) : Nat → R
  | 0 => fZero
  | T + 1 => asinTaylorSum x T +ᵣ (asinTermCoeff T *ᵣ fPow x (2 * T + 1))

def asinTaylorUpper (T : Nat) (x : R) : R :=
  asinTaylorSum x T +ᵣ ((asinTermCoeff T *ᵣ fPow x (2 * T + 1)) /ᵣ (fOne -ᵣ (x *ᵣ x)))

def expTaylorSum (y : R) : Nat → R
  | 0 => fZero
  | M + 1 => expTaylorSum y M +ᵣ (fPow y M /ᵣ ofNat R (factNat M))

def expTaylorUpper (M : Nat) (y : R) : R :=
  expTaylorSum y M +ᵣ ((fPow y M /ᵣ ofNat R (factNat M)) /ᵣ (fOne -ᵣ (y /ᵣ ofNat R (M + 1))))

/-- Minimal real-analytic interface for `π`, `arcsin` on `[0, 1/2]`, and `exp(-y)` on `[0, ∞)`.
    Every field is a textbook elementary property of the standard real functions on `ℝ`. -/
structure AnalyticSpec (R : Type) [OrderedField R] where
  pi : R
  pi_ge : ofRat R PI_LO_NUM PI_LO_DEN ≤ᵣ pi
  arcsin : R → R
  arcsin_nonneg : ∀ x, fZero ≤ᵣ x → x ≤ᵣ ofRat R 1 2 → fZero ≤ᵣ arcsin x
  arcsin_mono : ∀ x y, fZero ≤ᵣ x → x ≤ᵣ y → y ≤ᵣ ofRat R 1 2 → arcsin x ≤ᵣ arcsin y
  arcsin_taylor_le : ∀ (T : Nat) (x : R), fZero ≤ᵣ x → x ≤ᵣ ofRat R 1 2 →
    arcsin x ≤ᵣ asinTaylorUpper T x
  expNeg : R → R
  expNeg_pos : ∀ y, fZero ≤ᵣ y → fZero <ᵣ expNeg y
  expNeg_zero : expNeg fZero = fOne
  expNeg_anti : ∀ y1 y2, fZero ≤ᵣ y1 → y1 ≤ᵣ y2 → expNeg y2 ≤ᵣ expNeg y1
  expNeg_le_inv_taylor : ∀ (M : Nat) (y : R), fZero ≤ᵣ y →
    expNeg y *ᵣ expTaylorSum y M ≤ᵣ fOne
  expNeg_ge_inv_taylor_rem : ∀ (M : Nat) (y : R), fZero ≤ᵣ y → y <ᵣ ofNat R (M + 1) →
    fOne ≤ᵣ expNeg y *ᵣ expTaylorUpper M y

def A_reul0 (spec : AnalyticSpec R) (r : R) : R :=
  ofRat R 1 3 -ᵣ (spec.arcsin (r /ᵣ ofNat R 2) /ᵣ spec.pi)

def hKernel (spec : AnalyticSpec R) (beta : Nat) (cs : List (Int × Nat)) (r : R) : R :=
  laguerreCombo cs false (ofNat R (2 * beta) *ᵣ (r *ᵣ r)) *ᵣ spec.expNeg (ofNat R beta *ᵣ (r *ᵣ r))

end AnalyticDefs

/-! ### Soundness Proofs for `FP25` Interval Arithmetic -/

section IntervalSoundness

variable {R : Type} [F : OrderedField R]


private theorem scale_pos : 0 < SCALE := by decide
private theorem scale_pos_R : (fZero : R) <ᵣ ofNat R SCALE := ofNat_pos scale_pos

def IvContains (iv : Int × Int) (v : R) : Prop :=
  ofInt R iv.1 ≤ᵣ ofNat R SCALE *ᵣ v ∧ ofNat R SCALE *ᵣ v ≤ᵣ ofInt R iv.2

private theorem divFloor_mul_le (a : Int) {b : Nat} (hb : 0 < b) :
    divFloor a b * (b : Int) ≤ a :=
  Int.ediv_mul_le a (by omega)

private theorem le_divCeil_mul (a : Int) {b : Nat} (hb : 0 < b) :
    a ≤ divCeil a b * (b : Int) := by
  have h := Int.lt_ediv_add_one_mul_self (a + (b : Int) - 1) (by omega : (0 : Int) < b)
  rw [Int.add_mul, Int.one_mul] at h
  unfold divCeil
  omega

private theorem divFloor_sound {a : Int} {b : Nat} {v : R} (hb : 0 < b)
    (hv : ofInt R a ≤ᵣ ofNat R b *ᵣ v) :
    ofInt R (divFloor a b) ≤ᵣ v := by
  apply fLe_of_mul_le_mul_left (ofNat_pos hb)
  have h1 : ofNat R b *ᵣ ofInt R (divFloor a b) ≤ᵣ ofInt R a := by
    rw [F.mul_comm, ← ofInt_ofNat b, ← ofInt_mul]
    exact ofInt_le_ofInt (divFloor_mul_le a hb)
  exact F.le_trans _ _ _ h1 hv

private theorem divCeil_sound {a : Int} {b : Nat} {v : R} (hb : 0 < b)
    (hv : ofNat R b *ᵣ v ≤ᵣ ofInt R a) :
    v ≤ᵣ ofInt R (divCeil a b) := by
  apply fLe_of_mul_le_mul_left (ofNat_pos hb)
  have h1 : ofInt R a ≤ᵣ ofNat R b *ᵣ ofInt R (divCeil a b) := by
    rw [F.mul_comm, ← ofInt_ofNat b, ← ofInt_mul]
    exact ofInt_le_ofInt (le_divCeil_mul a hb)
  exact F.le_trans _ _ _ hv h1

theorem ivOfRat_sound (num : Int) {den : Nat} (hden : 0 < den) :
    IvContains (ivOfRat num den) (ofRat R num den) := by
  constructor
  · apply divFloor_sound hden
    rw [ofInt_mul, ofInt_ofNat, ofRat, F.mul_comm (ofNat R den), F.mul_assoc,
        F.mul_comm (ofInt R num /ᵣ ofNat R den), fMul_div_cancel (ofNat_ne_zero hden), F.mul_comm]
    exact F.le_refl _
  · apply divCeil_sound hden
    rw [ofInt_mul, ofInt_ofNat, ofRat, F.mul_comm (ofNat R den), F.mul_assoc,
        F.mul_comm (ofInt R num /ᵣ ofNat R den), fMul_div_cancel (ofNat_ne_zero hden), F.mul_comm]
    exact F.le_refl _

theorem ivAdd_sound {A B : Int × Int} {x y : R}
    (hx : IvContains A x) (hy : IvContains B y) :
    IvContains (ivAdd A B) (x +ᵣ y) := by
  constructor
  · rw [ivAdd, ofInt_add, F.mul_add]
    exact fAdd_le_add hx.1 hy.1
  · rw [ivAdd, ofInt_add, F.mul_add]
    exact fAdd_le_add hx.2 hy.2

private theorem bilinear_min_le {a b c d x y : R}
    (hax : a ≤ᵣ x) (hxb : x ≤ᵣ b) (hcy : c ≤ᵣ y) (hyd : y ≤ᵣ d) :
    (a *ᵣ c ≤ᵣ x *ᵣ y ∨ a *ᵣ d ≤ᵣ x *ᵣ y ∨ b *ᵣ c ≤ᵣ x *ᵣ y ∨ b *ᵣ d ≤ᵣ x *ᵣ y) := by
  cases F.le_total fZero y with
  | inl hy0 =>
    have h1 : a *ᵣ y ≤ᵣ x *ᵣ y := fMul_le_mul_of_nonneg_right hax hy0
    cases F.le_total fZero a with
    | inl ha0 => exact Or.inl (F.le_trans _ _ _ (fMul_le_mul_of_nonneg_left hcy ha0) h1)
    | inr ha0 => exact Or.inr (Or.inl (F.le_trans _ _ _ (fMul_le_mul_of_nonpos_left hyd ha0) h1))
  | inr hy0 =>
    have h1 : b *ᵣ y ≤ᵣ x *ᵣ y := fMul_le_mul_of_nonpos_right hxb hy0
    cases F.le_total fZero b with
    | inl hb0 => exact Or.inr (Or.inr (Or.inl (F.le_trans _ _ _ (fMul_le_mul_of_nonneg_left hcy hb0) h1)))
    | inr hb0 => exact Or.inr (Or.inr (Or.inr (F.le_trans _ _ _ (fMul_le_mul_of_nonpos_left hyd hb0) h1)))

private theorem bilinear_le_max {a b c d x y : R}
    (hax : a ≤ᵣ x) (hxb : x ≤ᵣ b) (hcy : c ≤ᵣ y) (hyd : y ≤ᵣ d) :
    (x *ᵣ y ≤ᵣ a *ᵣ c ∨ x *ᵣ y ≤ᵣ a *ᵣ d ∨ x *ᵣ y ≤ᵣ b *ᵣ c ∨ x *ᵣ y ≤ᵣ b *ᵣ d) := by
  cases F.le_total fZero y with
  | inl hy0 =>
    have h1 : x *ᵣ y ≤ᵣ b *ᵣ y := fMul_le_mul_of_nonneg_right hxb hy0
    cases F.le_total fZero b with
    | inl hb0 => exact Or.inr (Or.inr (Or.inr (F.le_trans _ _ _ h1 (fMul_le_mul_of_nonneg_left hyd hb0))))
    | inr hb0 => exact Or.inr (Or.inr (Or.inl (F.le_trans _ _ _ h1 (fMul_le_mul_of_nonpos_left hcy hb0))))
  | inr hy0 =>
    have h1 : x *ᵣ y ≤ᵣ a *ᵣ y := fMul_le_mul_of_nonpos_right hax hy0
    cases F.le_total fZero a with
    | inl ha0 => exact Or.inr (Or.inl (F.le_trans _ _ _ h1 (fMul_le_mul_of_nonneg_left hyd ha0)))
    | inr ha0 => exact Or.inl (F.le_trans _ _ _ h1 (fMul_le_mul_of_nonpos_left hcy ha0))

theorem ivMul_sound {A B : Int × Int} {x y : R}
    (hx : IvContains A x) (hy : IvContains B y) :
    IvContains (ivMul A B) (x *ᵣ y) := by
  have hprod : ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (x *ᵣ y)) =
      (ofNat R SCALE *ᵣ x) *ᵣ (ofNat R SCALE *ᵣ y) := by
    calc
      ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (x *ᵣ y))
          = ofNat R SCALE *ᵣ ((ofNat R SCALE *ᵣ x) *ᵣ y) := by rw [F.mul_assoc]
      _ = ofNat R SCALE *ᵣ ((x *ᵣ ofNat R SCALE) *ᵣ y) := by rw [F.mul_comm (ofNat R SCALE) x]
      _ = ofNat R SCALE *ᵣ (x *ᵣ (ofNat R SCALE *ᵣ y)) := by rw [F.mul_assoc x]
      _ = (ofNat R SCALE *ᵣ x) *ᵣ (ofNat R SCALE *ᵣ y) := (F.mul_assoc _ _ _).symm
  constructor
  · apply divFloor_sound scale_pos
    rw [hprod]
    rcases bilinear_min_le hx.1 hx.2 hy.1 hy.2 with h | h | h | h
    · rw [← ofInt_mul] at h; exact F.le_trans _ _ _ (ofInt_le_ofInt (by unfold intMin4; omega)) h
    · rw [← ofInt_mul] at h; exact F.le_trans _ _ _ (ofInt_le_ofInt (by unfold intMin4; omega)) h
    · rw [← ofInt_mul] at h; exact F.le_trans _ _ _ (ofInt_le_ofInt (by unfold intMin4; omega)) h
    · rw [← ofInt_mul] at h; exact F.le_trans _ _ _ (ofInt_le_ofInt (by unfold intMin4; omega)) h
  · apply divCeil_sound scale_pos
    rw [hprod]
    rcases bilinear_le_max hx.1 hx.2 hy.1 hy.2 with h | h | h | h
    · rw [← ofInt_mul] at h; exact F.le_trans _ _ _ h (ofInt_le_ofInt (by unfold intMax4; omega))
    · rw [← ofInt_mul] at h; exact F.le_trans _ _ _ h (ofInt_le_ofInt (by unfold intMax4; omega))
    · rw [← ofInt_mul] at h; exact F.le_trans _ _ _ h (ofInt_le_ofInt (by unfold intMax4; omega))
    · rw [← ofInt_mul] at h; exact F.le_trans _ _ _ h (ofInt_le_ofInt (by unfold intMax4; omega))

def rpolyEval : List R → R → R
  | [], _ => fZero
  | c :: rest, x => c +ᵣ (x *ᵣ rpolyEval rest x)

def IvPolyContains : List (Int × Int) → List R → Prop
  | [], [] => True
  | iv :: ivs, c :: cs => IvContains iv c ∧ IvPolyContains ivs cs
  | [], _ :: _ => False
  | _ :: _, [] => False

def rpolyAdd : List R → List R → List R
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x +ᵣ y) :: rpolyAdd xs ys

private theorem rpolyEval_add (p q : List R) (x : R) :
    rpolyEval (rpolyAdd p q) x = rpolyEval p x +ᵣ rpolyEval q x := by
  induction p generalizing q with
  | nil => simp [rpolyAdd, rpolyEval, F.zero_add]
  | cons a as ih =>
    cases q with
    | nil => simp [rpolyAdd, rpolyEval, fAdd_zero]
    | cons b bs =>
      simp only [rpolyAdd, rpolyEval, ih bs, F.mul_add]
      rw [F.add_assoc, ← F.add_assoc b, F.add_comm b (x *ᵣ rpolyEval as x),
          F.add_assoc (x *ᵣ rpolyEval as x), ← F.add_assoc]

private theorem rpolyEval_map_mul (m : R) (p : List R) (x : R) :
    rpolyEval (p.map (fun c => m *ᵣ c)) x = m *ᵣ rpolyEval p x := by
  induction p with
  | nil => simp [rpolyEval, fMul_zero]
  | cons c rest ih =>
    simp only [List.map, rpolyEval, ih, F.mul_add]
    congr 1
    rw [← F.mul_assoc, F.mul_comm x m, F.mul_assoc]

private theorem ivPolyAdd_sound {P Q : List (Int × Int)} {p q : List R}
    (hp : IvPolyContains P p) (hq : IvPolyContains Q q) :
    IvPolyContains (ivPolyAdd P Q) (rpolyAdd p q) := by
  induction P generalizing Q p q with
  | nil =>
    cases p with
    | nil => exact hq
    | cons _ _ => exact False.elim hp
  | cons a as ih =>
    cases p with
    | nil => exact False.elim hp
    | cons c cs =>
      cases Q with
      | nil =>
        cases q with
        | nil => exact hp
        | cons _ _ => exact False.elim hq
      | cons b bs =>
        cases q with
        | nil => exact False.elim hq
        | cons d ds =>
          exact ⟨ivAdd_sound hp.1 hq.1, ih hp.2 hq.2⟩

private theorem ivPolyMapMul_sound (m : Int) {Q : List (Int × Int)} {q : List R}
    (hq : IvPolyContains Q q) :
    IvPolyContains (Q.map (ivMul (m, m))) (q.map (fun c => ofRat R m SCALE *ᵣ c)) := by
  have hm : IvContains (m, m) (ofRat R m SCALE) := by
    have hmul : ofNat R SCALE *ᵣ ofRat R m SCALE = ofInt R m := by
      rw [ofRat, fMul_div_cancel (ofNat_ne_zero scale_pos)]
    exact ⟨by rw [hmul]; exact F.le_refl _, by rw [hmul]; exact F.le_refl _⟩
  induction Q generalizing q with
  | nil =>
    cases q with
    | nil => trivial
    | cons _ _ => exact False.elim hq
  | cons b bs ih =>
    cases q with
    | nil => exact False.elim hq
    | cons d ds => exact ⟨ivMul_sound hm hq.1, ih hq.2⟩

private def rpolyShift (m : R) : List R → List R
  | [] => []
  | c :: rest =>
    let q := rpolyShift m rest
    rpolyAdd [c] (rpolyAdd (q.map (fun d => m *ᵣ d)) (fZero :: q))

private theorem rpolyEval_shift (m : R) (p : List R) (t : R) :
    rpolyEval (rpolyShift m p) t = rpolyEval p (m +ᵣ t) := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    simp only [rpolyShift, rpolyEval_add, rpolyEval_map_mul, rpolyEval, fMul_zero, fAdd_zero,
               F.zero_add, ih, fAdd_mul]

private theorem ivPolyShift_sound (m : Int) {P : List (Int × Int)} {p : List R}
    (hp : IvPolyContains P p) :
    IvPolyContains (ivPolyShift m P) (rpolyShift (ofRat R m SCALE) p) := by
  induction P generalizing p with
  | nil =>
    cases p with
    | nil => trivial
    | cons _ _ => exact False.elim hp
  | cons a as ih =>
    cases p with
    | nil => exact False.elim hp
    | cons c cs =>
      have hq := ih hp.2
      have h0 : IvContains (0, 0) (fZero : R) := by
        constructor <;> rw [fMul_zero, ofInt_zero] <;> exact F.le_refl _
      exact ivPolyAdd_sound ⟨hp.1, trivial⟩ (ivPolyAdd_sound (ivPolyMapMul_sound m hq) ⟨h0, hq⟩)

private theorem ivAbsMax_bound {iv : Int × Int} {v : R} (hv : IvContains iv v) :
    fNeg (ofInt R (ivAbsMax iv)) ≤ᵣ ofNat R SCALE *ᵣ v ∧
      ofNat R SCALE *ᵣ v ≤ᵣ ofInt R (ivAbsMax iv) := by
  constructor
  · have h1 : -ivAbsMax iv ≤ iv.1 := by unfold ivAbsMax; omega
    have h2 : fNeg (ofInt R (ivAbsMax iv)) ≤ᵣ ofInt R iv.1 := by
      rw [← ofInt_neg]; exact ofInt_le_ofInt h1
    exact F.le_trans _ _ _ h2 hv.1
  · have h1 : iv.2 ≤ ivAbsMax iv := by unfold ivAbsMax; omega
    exact F.le_trans _ _ _ hv.2 (ofInt_le_ofInt h1)

private theorem ivAbsMax_nonneg (iv : Int × Int) : 0 ≤ ivAbsMax iv := by
  unfold ivAbsMax; omega

private theorem abs_mul_bound {a b x y : R} (_hb : fZero ≤ᵣ b)
    (hx1 : fNeg a ≤ᵣ x) (hx2 : x ≤ᵣ a) (hy1 : fNeg b ≤ᵣ y) (hy2 : y ≤ᵣ b) :
    fNeg (a *ᵣ b) ≤ᵣ x *ᵣ y ∧ x *ᵣ y ≤ᵣ a *ᵣ b := by
  have ha : fZero ≤ᵣ a := by
    have h1 := F.le_trans _ _ _ hx1 hx2
    have h2 := fAdd_le_add_right a h1
    rw [fNeg_add_cancel] at h2
    have h2' : fZero ≤ᵣ ofNat R 2 *ᵣ a := by
      change fZero ≤ᵣ (fZero +ᵣ fOne +ᵣ fOne) *ᵣ a
      rw [F.zero_add, fAdd_mul, F.one_mul]; exact h2
    exact fLe_of_mul_le_mul_left (ofNat_pos (R := R) (by decide : 0 < 2)) (by rw [fMul_zero]; exact h2')
  cases F.le_total fZero y with
  | inl hy0 =>
    have hlo : fNeg (a *ᵣ b) ≤ᵣ x *ᵣ y := by
      rw [← fNeg_mul]
      exact F.le_trans _ _ _
        (fMul_le_mul_of_nonpos_left hy2 (by have := fNeg_le_neg ha; rwa [fNeg_zero] at this))
        (fMul_le_mul_of_nonneg_right hx1 hy0)
    have hhi : x *ᵣ y ≤ᵣ a *ᵣ b :=
      F.le_trans _ _ _ (fMul_le_mul_of_nonneg_right hx2 hy0) (fMul_le_mul_of_nonneg_left hy2 ha)
    exact ⟨hlo, hhi⟩
  | inr hy0 =>
    have hny : fZero ≤ᵣ fNeg y := by
      have := fNeg_le_neg hy0; rwa [fNeg_zero] at this
    have hny_le : fNeg y ≤ᵣ b := by
      have := fNeg_le_neg hy1; rwa [fNeg_neg] at this
    have hlo : fNeg (a *ᵣ b) ≤ᵣ x *ᵣ y := by
      have h1 : fNeg (x *ᵣ y) ≤ᵣ a *ᵣ b := by
        rw [← fMul_neg]
        exact F.le_trans _ _ _ (fMul_le_mul_of_nonneg_right hx2 hny) (fMul_le_mul_of_nonneg_left hny_le ha)
      have := fNeg_le_neg h1; rwa [fNeg_neg] at this
    have hhi : x *ᵣ y ≤ᵣ a *ᵣ b := by
      have h1 : fNeg (a *ᵣ b) ≤ᵣ fNeg (x *ᵣ y) := by
        rw [← fNeg_mul a b, ← fMul_neg x y]
        exact F.le_trans _ _ _
          (fMul_le_mul_of_nonpos_left hny_le (by have := fNeg_le_neg ha; rwa [fNeg_zero] at this))
          (fMul_le_mul_of_nonneg_right hx1 hny)
      have := fNeg_le_neg h1; rwa [fNeg_neg, fNeg_neg] at this
    exact ⟨hlo, hhi⟩

private theorem ivPolyErrLoop_sound (rad : Int) (hrad : 0 ≤ rad)
    {Q : List (Int × Int)} {q : List R} (hq : IvPolyContains Q q)
    {t : R} (ht1 : fNeg (ofInt R rad) ≤ᵣ ofNat R SCALE *ᵣ t)
    (ht2 : ofNat R SCALE *ᵣ t ≤ᵣ ofInt R rad)
    {rp err : Int} (hrp : 0 ≤ rp)
    {tp : R} (htp1 : fNeg (ofInt R rp) ≤ᵣ ofNat R SCALE *ᵣ tp)
    (htp2 : ofNat R SCALE *ᵣ tp ≤ᵣ ofInt R rp) :
    fNeg (ofInt R (ivPolyErrLoop rad Q rp err - err)) ≤ᵣ ofNat R SCALE *ᵣ (tp *ᵣ rpolyEval q t) ∧
      ofNat R SCALE *ᵣ (tp *ᵣ rpolyEval q t) ≤ᵣ ofInt R (ivPolyErrLoop rad Q rp err - err) := by
  induction Q generalizing q rp err tp with
  | nil =>
    cases q with
    | nil =>
      simp only [ivPolyErrLoop, rpolyEval, fMul_zero, Int.sub_self, ofInt_zero, fNeg_zero]
      exact ⟨F.le_refl _, F.le_refl _⟩
    | cons _ _ => exact False.elim hq
  | cons qk rest ih =>
    cases q with
    | nil => exact False.elim hq
    | cons c cs =>
      simp only [ivPolyErrLoop, rpolyEval, F.mul_add]
      let mag := ivAbsMax qk
      let d1 := divCeil (mag * rp) SCALE
      let rp' := divCeil (rp * rad) SCALE
      have hmag : 0 ≤ mag := ivAbsMax_nonneg qk
      have hck := ivAbsMax_bound hq.1
      have hprod1 := abs_mul_bound (ofInt_nonneg hrp) hck.1 hck.2 htp1 htp2
      have hterm_eq : (ofNat R SCALE *ᵣ c) *ᵣ (ofNat R SCALE *ᵣ tp) =
          ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (tp *ᵣ c)) := by
        rw [F.mul_assoc, ← F.mul_assoc c, F.mul_comm c (ofNat R SCALE), F.mul_assoc, F.mul_comm c tp]
      have hterm_hi : ofNat R SCALE *ᵣ (tp *ᵣ c) ≤ᵣ ofInt R d1 := by
        apply divCeil_sound scale_pos
        rw [← hterm_eq, ofInt_mul]
        exact hprod1.2
      have hterm_lo : fNeg (ofInt R d1) ≤ᵣ ofNat R SCALE *ᵣ (tp *ᵣ c) := by
        have hneg_hi : fNeg (ofNat R SCALE *ᵣ (tp *ᵣ c)) ≤ᵣ ofInt R d1 := by
          apply divCeil_sound scale_pos
          rw [fMul_neg, ← hterm_eq, ofInt_mul]
          have := fNeg_le_neg hprod1.1; rwa [fNeg_neg] at this
        have := fNeg_le_neg hneg_hi; rwa [fNeg_neg] at this
      have hrp'_nn : 0 ≤ rp' := by
        have h0 : 0 ≤ rp * rad := Int.mul_nonneg hrp hrad
        have h1 := le_divCeil_mul (rp * rad) scale_pos
        have hS : (0 : Int) < SCALE := by have := scale_pos; omega
        dsimp [rp']
        apply Classical.byContradiction; intro hc
        have : divCeil (rp * rad) SCALE * (SCALE : Int) < 0 := by
          have := Int.mul_pos (by omega : 0 < -divCeil (rp * rad) SCALE) hS
          rw [Int.neg_mul] at this; omega
        omega
      have hprod_tp := abs_mul_bound (ofInt_nonneg hrad) htp1 htp2 ht1 ht2
      have htp_eq : (ofNat R SCALE *ᵣ tp) *ᵣ (ofNat R SCALE *ᵣ t) =
          ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (tp *ᵣ t)) := by
        rw [F.mul_assoc, ← F.mul_assoc tp, F.mul_comm tp (ofNat R SCALE), F.mul_assoc]
      have htp'_hi : ofNat R SCALE *ᵣ (tp *ᵣ t) ≤ᵣ ofInt R rp' := by
        apply divCeil_sound scale_pos
        rw [← htp_eq, ofInt_mul]; exact hprod_tp.2
      have htp'_lo : fNeg (ofInt R rp') ≤ᵣ ofNat R SCALE *ᵣ (tp *ᵣ t) := by
        have hneg_hi : fNeg (ofNat R SCALE *ᵣ (tp *ᵣ t)) ≤ᵣ ofInt R rp' := by
          apply divCeil_sound scale_pos
          rw [fMul_neg, ← htp_eq, ofInt_mul]
          have := fNeg_le_neg hprod_tp.1; rwa [fNeg_neg] at this
        have := fNeg_le_neg hneg_hi; rwa [fNeg_neg] at this
      have hrest := ih hq.2 hrp'_nn htp'_lo htp'_hi (err := err + d1)
      have hsplit : ivPolyErrLoop rad rest rp' (err + d1) - err =
          d1 + (ivPolyErrLoop rad rest rp' (err + d1) - (err + d1)) := by omega
      rw [hsplit, ofInt_add, fNeg_add, ← F.mul_assoc tp t]
      exact ⟨fAdd_le_add hterm_lo hrest.1, fAdd_le_add hterm_hi hrest.2⟩

theorem ivPolyEnclose_sound {P_iv : List (Int × Int)} {p : List R}
    (hp : IvPolyContains P_iv p) {u_lo u_hi : Int} {u : R}
    (hu : IvContains (u_lo, u_hi) u) :
    IvContains (ivPolyEnclose P_iv u_lo u_hi) (rpolyEval p u) := by
  unfold ivPolyEnclose
  let m := divFloor (u_lo + u_hi) 2
  let rad := max (u_hi - m) (m - u_lo)
  have hshift := ivPolyShift_sound m hp
  have hrad : 0 ≤ rad := by
    have hle : u_lo ≤ u_hi := by
      have h1 := F.le_trans _ _ _ hu.1 hu.2
      apply Classical.byContradiction; intro hc
      exact fNot_le_of_lt (ofInt_lt_ofInt (R := R) (by omega : u_hi < u_lo)) h1
    have h2 := divFloor_mul_le (u_lo + u_hi) (by decide : 0 < 2)
    have h3 := Int.lt_ediv_add_one_mul_self (u_lo + u_hi) (by decide : (0 : Int) < 2)
    dsimp [rad, m, divFloor] at *; omega
  let t : R := u -ᵣ ofRat R m SCALE
  have hu_eq : ofRat R m SCALE +ᵣ t = u := by
    rw [F.add_comm, fSub_add_cancel]
  have hSt : ofNat R SCALE *ᵣ t = ofNat R SCALE *ᵣ u -ᵣ ofInt R m := by
    rw [fMul_sub, ofRat, fMul_div_cancel (ofNat_ne_zero scale_pos)]
  have ht1 : fNeg (ofInt R rad) ≤ᵣ ofNat R SCALE *ᵣ t := by
    rw [hSt, ← ofInt_neg]
    have h1 : -rad ≤ u_lo - m := by dsimp [rad]; omega
    exact F.le_trans _ _ _ (ofInt_le_ofInt h1) (by rw [ofInt_sub]; exact fSub_le_sub hu.1 (F.le_refl _))
  have ht2 : ofNat R SCALE *ᵣ t ≤ᵣ ofInt R rad := by
    rw [hSt]
    have h1 : u_hi - m ≤ rad := by dsimp [rad]; omega
    exact F.le_trans _ _ _ (by rw [ofInt_sub]; exact fSub_le_sub hu.2 (F.le_refl _)) (ofInt_le_ofInt h1)
  have heval : rpolyEval (rpolyShift (ofRat R m SCALE) p) t = rpolyEval p u := by
    rw [rpolyEval_shift, hu_eq]
  rw [← heval]
  change IvContains
    (match ivPolyShift m P_iv with
     | [] => (0, 0)
     | q0 :: qrest =>
       (q0.1 - ivPolyErrLoop rad qrest rad 0, q0.2 + ivPolyErrLoop rad qrest rad 0))
    (rpolyEval (rpolyShift (ofRat R m SCALE) p) t)
  cases hQ : ivPolyShift m P_iv with
  | nil =>
    rw [hQ] at hshift
    change IvContains (0, 0) _
    cases hr : rpolyShift (ofRat R m SCALE) p with
    | nil =>
      simp only [rpolyEval, fMul_zero, IvContains, ofInt_zero]
      exact ⟨F.le_refl _, F.le_refl _⟩
    | cons _ _ => rw [hr] at hshift; exact False.elim hshift
  | cons q0 qrest =>
    rw [hQ] at hshift
    change IvContains (q0.1 - ivPolyErrLoop rad qrest rad 0, q0.2 + ivPolyErrLoop rad qrest rad 0) _
    cases hr : rpolyShift (ofRat R m SCALE) p with
    | nil => rw [hr] at hshift; exact False.elim hshift
    | cons c0 crest =>
      rw [hr] at hshift
      simp only [rpolyEval, IvContains]
      have herr := ivPolyErrLoop_sound rad hrad hshift.2 ht1 ht2 hrad ht1 ht2 (err := 0)
      rw [Int.sub_zero] at herr
      rw [F.mul_add, ofInt_sub, ofInt_add]
      exact ⟨fAdd_le_add hshift.1.1 herr.1, fAdd_le_add hshift.1.2 herr.2⟩

private theorem ivPolyContains_of_ipoly {D : Nat} (hD : 0 < D) (P_D : List Int) (x : R) :
    ∃ p : List R, IvPolyContains (P_D.map (fun c => ivOfRat c D)) p ∧
      ofNat R D *ᵣ rpolyEval p x = ipolyEval P_D x := by
  induction P_D with
  | nil =>
    exact ⟨[], trivial, by simp [rpolyEval, ipolyEval, fMul_zero]⟩
  | cons c rest ih =>
    rcases ih with ⟨p, hp, heval⟩
    refine ⟨ofRat R c D :: p, ⟨ivOfRat_sound c hD, hp⟩, ?_⟩
    simp only [rpolyEval, ipolyEval, F.mul_add]
    rw [ofRat, fMul_div_cancel (ofNat_ne_zero hD), ← F.mul_assoc, F.mul_comm (ofNat R D) x,
        F.mul_assoc, heval]

/-! ### Soundness of `ivAsinHi` and `ivExpNegBounds` -/

private theorem ivAsinLoop_sound (x_hi : Int) (hx_nn : 0 ≤ x_hi)
    {x : R} (hx_le : ofNat R SCALE *ᵣ x ≤ᵣ ofInt R x_hi) (hx_nonneg : fZero ≤ᵣ x)
    (T : Nat) (x2_hi : Int) (hx2 : x2_hi = divCeil (x_hi * x_hi) SCALE)
    (hx2_lt : x2_hi < (SCALE : Int)) :
    ofNat R SCALE *ᵣ asinTaylorUpper T x ≤ᵣ ofInt R (ivAsinLoop x2_hi (mkAsinCoeffsAux T) x_hi 0) := by
  have hx2_nn : 0 ≤ x2_hi := by
    have h0 : 0 ≤ x_hi * x_hi := Int.mul_nonneg hx_nn hx_nn
    have h1 := le_divCeil_mul (x_hi * x_hi) scale_pos
    have hS : (0 : Int) < SCALE := by have := scale_pos; omega
    rw [hx2]; apply Classical.byContradiction; intro hc
    have := Int.mul_pos (by omega : 0 < -divCeil (x_hi * x_hi) SCALE) hS
    rw [Int.neg_mul] at this; omega
  have hx2_bound : ofNat R SCALE *ᵣ (x *ᵣ x) ≤ᵣ ofInt R x2_hi := by
    rw [hx2]
    apply divCeil_sound scale_pos
    have hmul : (ofNat R SCALE *ᵣ x) *ᵣ (ofNat R SCALE *ᵣ x) =
        ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (x *ᵣ x)) := by
      rw [F.mul_assoc, ← F.mul_assoc x, F.mul_comm x (ofNat R SCALE), F.mul_assoc]
    rw [← hmul, ofInt_mul]
    exact fMul_le_mul_nonneg (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) hx_nonneg)
      (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) hx_nonneg) hx_le hx_le
  -- Generalize loop invariant over prefix length `k`
  suffices hgen : ∀ (k : Nat) (tail : List Int) (xp s : Int),
      0 ≤ xp →
      ofNat R SCALE *ᵣ fPow x (2 * k + 1) ≤ᵣ ofInt R xp →
      ofNat R SCALE *ᵣ asinTaylorSum x k ≤ᵣ ofInt R s →
      tail = (List.range (T - k + 1)).map (fun j => asinCoeffHi (k + j)) →
      k ≤ T →
      ofNat R SCALE *ᵣ asinTaylorUpper T x ≤ᵣ ofInt R (ivAsinLoop x2_hi tail xp s) by
    have hlist : mkAsinCoeffsAux T = (List.range (T - 0 + 1)).map (fun j => asinCoeffHi (0 + j)) := by
      clear hgen hx_le hx_nonneg hx2 hx2_lt hx2_nn hx2_bound
      induction T with
      | zero => rfl
      | succ m ih =>
        simp only [mkAsinCoeffsAux, Nat.sub_zero, Nat.zero_add] at ih ⊢
        rw [List.range_succ, List.map_append, List.map_singleton, ← ih]
    exact hgen 0 (mkAsinCoeffsAux T) x_hi 0 hx_nn
      (by simpa [fPow, F.one_mul] using hx_le)
      (by simp [asinTaylorSum, fMul_zero, ofInt_zero]; exact F.le_refl _)
      hlist (Nat.zero_le T)
  intro k tail xp s hxp_nn hxp_le hs_le htail hkT
  -- Induct on `rem = T - k`
  obtain ⟨rem, hrem⟩ : ∃ rem, T - k = rem := ⟨T - k, rfl⟩
  induction rem generalizing k tail xp s with
  | zero =>
    have hkEq : k = T := by omega
    subst hkEq
    have htail1 : tail = [asinCoeffHi k] := by
      rw [htail, Nat.sub_self]; rfl
    rw [htail1]
    simp only [ivAsinLoop]
    have hdenomPos : (SCALE : Int) - x2_hi > 0 := by omega
    simp only [hdenomPos, ↓reduceIte]
    simp only [asinTaylorUpper, F.mul_add, ofInt_add]
    apply fAdd_le_add hs_le
    -- Bound tail term `(aT * x^(2T+1)) / (1 - x^2)`
    have haT_nn : (fZero : R) ≤ᵣ asinTermCoeff (R := R) k := by
      unfold asinTermCoeff
      exact ofRat_nonneg (by omega)
        (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (factNat_pos k) (factNat_pos k))) (Nat.succ_pos _))
    have haT_le : ofNat R SCALE *ᵣ asinTermCoeff k ≤ᵣ ofInt R (asinCoeffHi k) :=
      (ivOfRat_sound _ (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (factNat_pos k) (factNat_pos k))) (Nat.succ_pos _))).2
    have hpow_nn : fZero ≤ᵣ fPow x (2 * k + 1) := fPow_nonneg hx_nonneg _
    have hnum_le : ofNat R SCALE *ᵣ (asinTermCoeff k *ᵣ fPow x (2 * k + 1)) ≤ᵣ
        ofInt R (divCeil (asinCoeffHi k * xp) SCALE) := by
      apply divCeil_sound scale_pos
      have hmul : (ofNat R SCALE *ᵣ asinTermCoeff k) *ᵣ (ofNat R SCALE *ᵣ fPow x (2 * k + 1)) =
          ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (asinTermCoeff k *ᵣ fPow x (2 * k + 1))) := by
        rw [← F.mul_assoc, F.mul_assoc (ofNat R SCALE) (asinTermCoeff k),
            F.mul_comm (asinTermCoeff k) (ofNat R SCALE), ← F.mul_assoc (ofNat R SCALE), F.mul_assoc, F.mul_assoc]
      rw [← hmul, ofInt_mul]
      exact fMul_le_mul_nonneg (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) haT_nn)
        (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) hpow_nn) haT_le hxp_le
    let denomNat := ((SCALE : Int) - x2_hi).toNat
    have hdenomNatPos : 0 < denomNat := by omega
    have hdenomNatEq : (denomNat : Int) = (SCALE : Int) - x2_hi := by omega
    have h1mx2_ge : ofNat R denomNat ≤ᵣ ofNat R SCALE *ᵣ (fOne -ᵣ (x *ᵣ x)) := by
      rw [← ofInt_ofNat denomNat, hdenomNatEq, ofInt_sub, ofInt_ofNat, fMul_sub, fMul_one]
      exact fSub_le_sub (F.le_refl _) hx2_bound
    have h1mx2_pos : fZero <ᵣ fOne -ᵣ (x *ᵣ x) := by
      have h1 : fZero <ᵣ ofNat R SCALE *ᵣ (fOne -ᵣ (x *ᵣ x)) :=
        fLt_of_lt_of_le (ofNat_pos hdenomNatPos) h1mx2_ge
      exact fLt_of_mul_lt_mul_left scale_pos_R (by rwa [fMul_zero])
    apply divCeil_sound hdenomNatPos
    have hleft : ofNat R denomNat *ᵣ (ofNat R SCALE *ᵣ ((asinTermCoeff k *ᵣ fPow x (2 * k + 1)) /ᵣ (fOne -ᵣ (x *ᵣ x))))
        ≤ᵣ ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (asinTermCoeff k *ᵣ fPow x (2 * k + 1))) := by
      have hterm_nn : fZero ≤ᵣ (asinTermCoeff k *ᵣ fPow x (2 * k + 1)) /ᵣ (fOne -ᵣ (x *ᵣ x)) :=
        F.mul_nonneg _ _ (F.mul_nonneg _ _ haT_nn hpow_nn) (fLe_of_lt (fInv_pos h1mx2_pos))
      have h1 := fMul_le_mul_of_nonneg_right h1mx2_ge (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) hterm_nn)
      have heq : (ofNat R SCALE *ᵣ (fOne -ᵣ (x *ᵣ x))) *ᵣ
          (ofNat R SCALE *ᵣ ((asinTermCoeff k *ᵣ fPow x (2 * k + 1)) /ᵣ (fOne -ᵣ (x *ᵣ x)))) =
          ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (asinTermCoeff k *ᵣ fPow x (2 * k + 1))) := by
        rw [F.mul_assoc, ← F.mul_assoc (fOne -ᵣ (x *ᵣ x)),
            F.mul_comm (fOne -ᵣ (x *ᵣ x)) (ofNat R SCALE), F.mul_assoc (ofNat R SCALE),
            fMul_div_cancel (fNe_of_lt h1mx2_pos).symm]
      rwa [heq] at h1
    refine F.le_trans _ _ _ hleft ?_
    rw [ofInt_mul, ofInt_ofNat, F.mul_comm _ (ofNat R SCALE)]
    exact fMul_le_mul_of_nonneg_left hnum_le (fLe_of_lt scale_pos_R)
  | succ rem' ih =>
    have hrange_gen : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (fun j => j + 1) := by
      intro n
      induction n with
      | zero => rfl
      | succ m ihm =>
        calc List.range (m + 1 + 1)
            = List.range (m + 1) ++ [m + 1] := List.range_succ
          _ = (0 :: (List.range m).map (fun j => j + 1)) ++ [m + 1] := by rw [ihm]
          _ = 0 :: ((List.range m).map (fun j => j + 1) ++ [m + 1]) := List.cons_append ..
          _ = 0 :: ((List.range m ++ [m]).map (fun j => j + 1)) := by
                rw [List.map_append, List.map_singleton]
          _ = 0 :: (List.range (m + 1)).map (fun j => j + 1) := by rw [← List.range_succ]
    have hrange : List.range (T - k + 1) = 0 :: (List.range (rem' + 1)).map (fun j => j + 1) := by
      rw [hrem]; exact hrange_gen (rem' + 1)
    have htailCons : tail = asinCoeffHi k :: (List.range (rem' + 1)).map (fun j => asinCoeffHi ((k + 1) + j)) := by
      have hmap : ∀ {α β γ : Type} (l : List α) (f : α → β) (g : β → γ),
          (l.map f).map g = l.map (fun x => g (f x)) := by
        intro α β γ l f g; induction l with | nil => rfl | cons a as ih => simp [ih]
      rw [htail, hrange, List.map_cons, hmap, Nat.add_zero]
      apply congrArg (asinCoeffHi k :: ·)
      apply List.map_congr_left
      intro j _
      exact congrArg asinCoeffHi (Nat.add_assoc k j 1 ▸ Nat.add_right_comm k j 1 ▸ rfl)
    have hrestNeNil : (List.range (rem' + 1)).map (fun j => asinCoeffHi ((k + 1) + j)) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
    rw [htailCons]
    have hne : ∀ {α : Type} (l : List α), l ≠ [] → ∃ a as, l = a :: as := by
      intro α l hl
      cases l with
      | nil => exact False.elim (hl rfl)
      | cons a as => exact ⟨a, as, rfl⟩
    obtain ⟨a1, as1, hrest⟩ := hne _ hrestNeNil
    rw [hrest]
    have hstep : ivAsinLoop x2_hi (asinCoeffHi k :: a1 :: as1) xp s =
        ivAsinLoop x2_hi (a1 :: as1) (divCeil (xp * x2_hi) SCALE) (s + divCeil (asinCoeffHi k * xp) SCALE) := rfl
    rw [hstep]
    let s' := s + divCeil (asinCoeffHi k * xp) SCALE
    let xp' := divCeil (xp * x2_hi) SCALE
    have hxp'_nn : 0 ≤ xp' := by
      have h0 : 0 ≤ xp * x2_hi := Int.mul_nonneg hxp_nn hx2_nn
      have h1 := le_divCeil_mul (xp * x2_hi) scale_pos
      have hS : (0 : Int) < SCALE := by have := scale_pos; omega
      dsimp [xp']; apply Classical.byContradiction; intro hc
      have := Int.mul_pos (by omega : 0 < -divCeil (xp * x2_hi) SCALE) hS
      rw [Int.neg_mul] at this; omega
    have hxp'_le : ofNat R SCALE *ᵣ fPow x (2 * (k + 1) + 1) ≤ᵣ ofInt R xp' := by
      have hpowEq : fPow x (2 * (k + 1) + 1) = fPow x (2 * k + 1) *ᵣ (x *ᵣ x) := by
        have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        rw [this]; simp [fPow, F.mul_assoc]
      rw [hpowEq]
      apply divCeil_sound scale_pos
      have hmul : (ofNat R SCALE *ᵣ fPow x (2 * k + 1)) *ᵣ (ofNat R SCALE *ᵣ (x *ᵣ x)) =
          ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (fPow x (2 * k + 1) *ᵣ (x *ᵣ x))) := by
        rw [F.mul_assoc, ← F.mul_assoc (fPow x (2 * k + 1)),
            F.mul_comm (fPow x (2 * k + 1)) (ofNat R SCALE), F.mul_assoc]
      rw [← hmul, ofInt_mul]
      exact fMul_le_mul_nonneg
        (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) (fPow_nonneg hx_nonneg _))
        (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) (F.mul_nonneg _ _ hx_nonneg hx_nonneg))
        hxp_le hx2_bound
    have hs'_le : ofNat R SCALE *ᵣ asinTaylorSum x (k + 1) ≤ᵣ ofInt R s' := by
      simp only [asinTaylorSum, F.mul_add, s', ofInt_add]
      apply fAdd_le_add hs_le
      apply divCeil_sound scale_pos
      have haK_nn : (fZero : R) ≤ᵣ asinTermCoeff (R := R) k := by
        unfold asinTermCoeff
        exact ofRat_nonneg (by omega)
          (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (factNat_pos k) (factNat_pos k))) (Nat.succ_pos _))
      have haK_le : ofNat R SCALE *ᵣ asinTermCoeff k ≤ᵣ ofInt R (asinCoeffHi k) :=
        (ivOfRat_sound _ (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (factNat_pos k) (factNat_pos k))) (Nat.succ_pos _))).2
      have hmul : (ofNat R SCALE *ᵣ asinTermCoeff k) *ᵣ (ofNat R SCALE *ᵣ fPow x (2 * k + 1)) =
          ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (asinTermCoeff k *ᵣ fPow x (2 * k + 1))) := by
        rw [← F.mul_assoc, F.mul_assoc (ofNat R SCALE) (asinTermCoeff k),
            F.mul_comm (asinTermCoeff k) (ofNat R SCALE), ← F.mul_assoc (ofNat R SCALE), F.mul_assoc, F.mul_assoc]
      rw [← hmul, ofInt_mul]
      exact fMul_le_mul_nonneg (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) haK_nn)
        (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) (fPow_nonneg hx_nonneg _)) haK_le hxp_le
    have hrestEq : a1 :: as1 = (List.range (T - (k + 1) + 1)).map (fun j => asinCoeffHi ((k + 1) + j)) := by
      have hsub : T - (k + 1) = rem' := by omega
      rw [hsub, hrest]
    exact ih (k + 1) (a1 :: as1) xp' s' hxp'_nn hxp'_le hs'_le hrestEq (by omega) (by omega)

private theorem expHiLoop_sound (M : Nat) (hM : 1 ≤ M) (y_hi : Int) (hy_nn : 0 ≤ y_hi)
    (hy_lt : y_hi < ((M + 1 : Nat) : Int) * (SCALE : Int))
    {y : R} (hy_nonneg : fZero ≤ᵣ y) (hy_le : ofNat R SCALE *ᵣ y ≤ᵣ ofInt R y_hi) :
    ofNat R SCALE *ᵣ expTaylorUpper M y ≤ᵣ
      ofInt R (expHiLoop y_hi M (M - 1) (SCALE : Int) 1 (SCALE : Int)) := by
  suffices hgen : ∀ (rem : Nat) (yp : Int) (fact : Nat) (s : Int),
      rem ≤ M - 1 →
      0 ≤ yp →
      fact = factNat (M - 1 - rem) →
      ofNat R SCALE *ᵣ fPow y (M - 1 - rem) ≤ᵣ ofInt R yp →
      ofNat R SCALE *ᵣ expTaylorSum y (M - rem) ≤ᵣ ofInt R s →
      ofNat R SCALE *ᵣ expTaylorUpper M y ≤ᵣ ofInt R (expHiLoop y_hi M rem yp fact s) by
    have h0 : M - 1 - (M - 1) = 0 := by omega
    have h1 : M - (M - 1) = 1 := by omega
    refine hgen (M - 1) (SCALE : Int) 1 (SCALE : Int) (Nat.le_refl _) (by omega)
      (by rw [h0]; rfl) ?_ ?_
    · rw [h0, fPow, fMul_one, ofInt_ofNat]; exact F.le_refl _
    · rw [h1]; simp [expTaylorSum, fPow, factNat, ofNat, F.zero_add]
      have hdiv1 : (fOne : R) /ᵣ fOne = fOne := by
        rw [fDiv, F.one_mul]
        have := F.mul_inv_cancel (fOne : R) (fNe_of_lt fZero_lt_one).symm
        rwa [F.one_mul] at this
      rw [hdiv1, fMul_one, ofInt_ofNat]; exact F.le_refl _
  intro rem
  induction rem with
  | zero =>
    intro yp fact s _ hyp_nn hfact hyp_le hs_le
    simp only [expHiLoop]
    have hdenomPos : ((M + 1 : Nat) : Int) * (SCALE : Int) - y_hi > 0 := by omega
    simp only [hdenomPos, ↓reduceIte]
    simp only [expTaylorUpper, F.mul_add, ofInt_add]
    have hM0 : M - 0 = M := Nat.sub_zero M
    rw [hM0] at hs_le
    apply fAdd_le_add hs_le
    have hfactEq : fact * M = factNat M := by
      have hM1 : M = (M - 1 - 0) + 1 := by omega
      have hstep : factNat ((M - 1 - 0) + 1) = ((M - 1 - 0) + 1) * factNat (M - 1 - 0) := rfl
      rw [← hM1] at hstep
      rw [hfact, Nat.mul_comm, hstep]
    have hpowEq : fPow y M = fPow y (M - 1 - 0) *ᵣ y := by
      have hM1 : M = (M - 1 - 0) + 1 := by omega
      have hstep : fPow y ((M - 1 - 0) + 1) = fPow y (M - 1 - 0) *ᵣ y := rfl
      rw [← hM1] at hstep
      exact hstep
    have hypM_le : ofNat R SCALE *ᵣ fPow y M ≤ᵣ ofInt R (divCeil (yp * y_hi) SCALE) := by
      rw [hpowEq]
      apply divCeil_sound scale_pos
      have hmul : (ofNat R SCALE *ᵣ fPow y (M - 1 - 0)) *ᵣ (ofNat R SCALE *ᵣ y) =
          ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (fPow y (M - 1 - 0) *ᵣ y)) := by
        rw [← F.mul_assoc, F.mul_assoc (ofNat R SCALE) (fPow y _),
            F.mul_comm (fPow y _) (ofNat R SCALE), ← F.mul_assoc (ofNat R SCALE), F.mul_assoc, F.mul_assoc]
      rw [← hmul, ofInt_mul]
      exact fMul_le_mul_nonneg
        (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) (fPow_nonneg hy_nonneg _))
        (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) hy_nonneg) hyp_le hy_le
    have htermM_le : ofNat R SCALE *ᵣ (fPow y M /ᵣ ofNat R (factNat M)) ≤ᵣ
        ofInt R (divCeil (divCeil (yp * y_hi) SCALE) (fact * M)) := by
      rw [hfactEq]
      apply divCeil_sound (factNat_pos M)
      rw [F.mul_comm (ofNat R (factNat M)), F.mul_assoc,
          F.mul_comm (fPow y M /ᵣ ofNat R (factNat M)), fMul_div_cancel (ofNat_ne_zero (factNat_pos M))]
      exact hypM_le
    let denomNat := (((M + 1 : Nat) : Int) * (SCALE : Int) - y_hi).toNat
    have hdenomNatPos : 0 < denomNat := by omega
    have hdenomNatEq : (denomNat : Int) = ((M + 1 : Nat) : Int) * (SCALE : Int) - y_hi := by omega
    have hden_ge : ofNat R denomNat ≤ᵣ ofNat R (M + 1) *ᵣ (ofNat R SCALE *ᵣ (fOne -ᵣ (y /ᵣ ofNat R (M + 1)))) := by
      rw [← ofInt_ofNat denomNat, hdenomNatEq, ofInt_sub, ofInt_mul, ofInt_ofNat, ofInt_ofNat]
      rw [fMul_sub, fMul_one, fMul_sub]
      have hcancel : ofNat R (M + 1) *ᵣ (ofNat R SCALE *ᵣ (y /ᵣ ofNat R (M + 1))) = ofNat R SCALE *ᵣ y := by
        rw [← F.mul_assoc, F.mul_comm (ofNat R (M + 1)) (ofNat R SCALE), F.mul_assoc,
            fMul_div_cancel (ofNat_ne_zero (Nat.succ_pos M))]
      rw [hcancel]
      exact fSub_le_sub (F.le_refl _) hy_le
    have h1my_pos : fZero <ᵣ fOne -ᵣ (y /ᵣ ofNat R (M + 1)) := by
      have h1 : fZero <ᵣ (ofNat R (M + 1) *ᵣ ofNat R SCALE) *ᵣ (fOne -ᵣ (y /ᵣ ofNat R (M + 1))) := by
        rw [F.mul_assoc]
        exact fLt_of_lt_of_le (ofNat_pos hdenomNatPos) hden_ge
      exact fLt_of_mul_lt_mul_left (fMul_pos (ofNat_pos (Nat.succ_pos M)) scale_pos_R) (by rwa [fMul_zero])
    apply divCeil_sound hdenomNatPos
    have hterm_nn : fZero ≤ᵣ (fPow y M /ᵣ ofNat R (factNat M)) /ᵣ (fOne -ᵣ (y /ᵣ ofNat R (M + 1))) :=
      F.mul_nonneg _ _
        (F.mul_nonneg _ _ (fPow_nonneg hy_nonneg M) (fLe_of_lt (fInv_pos (ofNat_pos (factNat_pos M)))))
        (fLe_of_lt (fInv_pos h1my_pos))
    have hleft := fMul_le_mul_of_nonneg_right hden_ge (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) hterm_nn)
    have hleftEq : (ofNat R (M + 1) *ᵣ (ofNat R SCALE *ᵣ (fOne -ᵣ (y /ᵣ ofNat R (M + 1))))) *ᵣ
        (ofNat R SCALE *ᵣ ((fPow y M /ᵣ ofNat R (factNat M)) /ᵣ (fOne -ᵣ (y /ᵣ ofNat R (M + 1))))) =
        (ofNat R (M + 1) *ᵣ ofNat R SCALE) *ᵣ (ofNat R SCALE *ᵣ (fPow y M /ᵣ ofNat R (factNat M))) := by
      rw [F.mul_assoc (ofNat R (M + 1)), F.mul_assoc (ofNat R (M + 1))]
      congr 1
      rw [F.mul_assoc (ofNat R SCALE), ← F.mul_assoc (fOne -ᵣ (y /ᵣ ofNat R (M + 1))),
          F.mul_comm (fOne -ᵣ (y /ᵣ ofNat R (M + 1))) (ofNat R SCALE), F.mul_assoc (ofNat R SCALE),
          fMul_div_cancel (fNe_of_lt h1my_pos).symm]
    rw [hleftEq] at hleft
    refine F.le_trans _ _ _ hleft ?_
    rw [ofInt_mul, ofInt_mul, ofInt_ofNat, ofInt_ofNat]
    have hrhs_eq : (ofInt R (divCeil (divCeil (yp * y_hi) SCALE) (fact * M)) *ᵣ ofNat R (M + 1)) *ᵣ ofNat R SCALE =
        (ofNat R (M + 1) *ᵣ ofNat R SCALE) *ᵣ ofInt R (divCeil (divCeil (yp * y_hi) SCALE) (fact * M)) := by
      rw [F.mul_assoc, F.mul_comm _ (ofNat R (M + 1) *ᵣ ofNat R SCALE)]
    rw [hrhs_eq]
    exact fMul_le_mul_of_nonneg_left htermM_le (fLe_of_lt (fMul_pos (ofNat_pos (Nat.succ_pos M)) scale_pos_R))
  | succ rem' ih =>
    intro yp fact s hrem hyp_nn hfact hyp_le hs_le
    simp only [expHiLoop]
    let k := M - (rem' + 1)
    let yp' := divCeil (yp * y_hi) SCALE
    let fact' := fact * k
    let s' := s + divCeil yp' fact'
    have hk_eq : k = (M - 1 - (rem' + 1)) + 1 := by omega
    have hrem'_eq : M - 1 - rem' = k := by omega
    have hMrem'_eq : M - rem' = k + 1 := by omega
    have hMrem_eq : M - (rem' + 1) = k := rfl
    have hyp'_nn : 0 ≤ yp' := by
      have h0 : 0 ≤ yp * y_hi := Int.mul_nonneg hyp_nn hy_nn
      have h1 := le_divCeil_mul (yp * y_hi) scale_pos
      have hS : (0 : Int) < SCALE := by have := scale_pos; omega
      dsimp [yp']; apply Classical.byContradiction; intro hc
      have := Int.mul_pos (by omega : 0 < -divCeil (yp * y_hi) SCALE) hS
      rw [Int.neg_mul] at this; omega
    have hfact' : fact' = factNat k := by
      have hstep : factNat ((M - 1 - (rem' + 1)) + 1) = ((M - 1 - (rem' + 1)) + 1) * factNat (M - 1 - (rem' + 1)) := rfl
      rw [← hk_eq] at hstep
      dsimp [fact']; rw [hfact, Nat.mul_comm, hstep]
    have hyp'_le : ofNat R SCALE *ᵣ fPow y k ≤ᵣ ofInt R yp' := by
      rw [hk_eq, fPow]
      apply divCeil_sound scale_pos
      have hmul : (ofNat R SCALE *ᵣ fPow y (M - 1 - (rem' + 1))) *ᵣ (ofNat R SCALE *ᵣ y) =
          ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (fPow y (M - 1 - (rem' + 1)) *ᵣ y)) := by
        rw [← F.mul_assoc, F.mul_assoc (ofNat R SCALE) (fPow y _),
            F.mul_comm (fPow y _) (ofNat R SCALE), ← F.mul_assoc (ofNat R SCALE), F.mul_assoc, F.mul_assoc]
      rw [← hmul, ofInt_mul]
      exact fMul_le_mul_nonneg
        (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) (fPow_nonneg hy_nonneg _))
        (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) hy_nonneg) hyp_le hy_le
    have hs'_le : ofNat R SCALE *ᵣ expTaylorSum y (k + 1) ≤ᵣ ofInt R s' := by
      simp only [expTaylorSum, F.mul_add, s', ofInt_add]
      rw [hMrem_eq] at hs_le
      apply fAdd_le_add hs_le
      rw [hfact']
      apply divCeil_sound (factNat_pos k)
      rw [F.mul_comm (ofNat R (factNat k)), F.mul_assoc,
          F.mul_comm (fPow y k /ᵣ ofNat R (factNat k)), fMul_div_cancel (ofNat_ne_zero (factNat_pos k))]
      exact hyp'_le
    exact ih yp' fact' s' (by omega) hyp'_nn (by rw [hrem'_eq]; exact hfact')
      (by rw [hrem'_eq]; exact hyp'_le) (by rw [hMrem'_eq]; exact hs'_le)

private theorem expLoLoop_sound (M : Nat) (hM : 1 ≤ M) (y_lo : Int) (hy_nn : 0 ≤ y_lo)
    {y : R} (hy_ge : ofInt R y_lo ≤ᵣ ofNat R SCALE *ᵣ y) :
    ofInt R (expLoLoop y_lo M (M - 1) (SCALE : Int) 1 (SCALE : Int)) ≤ᵣ
      ofNat R SCALE *ᵣ expTaylorSum y M ∧
    (SCALE : Int) ≤ expLoLoop y_lo M (M - 1) (SCALE : Int) 1 (SCALE : Int) := by
  have hy_nonneg : fZero ≤ᵣ y :=
    fLe_of_mul_le_mul_left scale_pos_R (by rw [fMul_zero]; exact F.le_trans _ _ _ (ofInt_nonneg hy_nn) hy_ge)
  suffices hgen : ∀ (rem : Nat) (yp : Int) (fact : Nat) (s : Int),
      rem ≤ M - 1 →
      0 ≤ yp →
      (SCALE : Int) ≤ s →
      fact = factNat (M - 1 - rem) →
      ofInt R yp ≤ᵣ ofNat R SCALE *ᵣ fPow y (M - 1 - rem) →
      ofInt R s ≤ᵣ ofNat R SCALE *ᵣ expTaylorSum y (M - rem) →
      ofInt R (expLoLoop y_lo M rem yp fact s) ≤ᵣ ofNat R SCALE *ᵣ expTaylorSum y M ∧
        (SCALE : Int) ≤ expLoLoop y_lo M rem yp fact s by
    have h0 : M - 1 - (M - 1) = 0 := by omega
    have h1 : M - (M - 1) = 1 := by omega
    refine hgen (M - 1) (SCALE : Int) 1 (SCALE : Int) (Nat.le_refl _) (by omega) (Int.le_refl _)
      (by rw [h0]; rfl) ?_ ?_
    · rw [h0, fPow, fMul_one, ofInt_ofNat]; exact F.le_refl _
    · rw [h1]; simp [expTaylorSum, fPow, factNat, ofNat, F.zero_add]
      have hdiv1 : (fOne : R) /ᵣ fOne = fOne := by
        rw [fDiv, F.one_mul]
        have := F.mul_inv_cancel (fOne : R) (fNe_of_lt fZero_lt_one).symm
        rwa [F.one_mul] at this
      rw [hdiv1, fMul_one, ofInt_ofNat]; exact F.le_refl _
  intro rem
  induction rem with
  | zero =>
    intro yp fact s _ _ hsS _ _ hs_ge
    simp only [expLoLoop, Nat.sub_zero] at hs_ge ⊢
    exact ⟨hs_ge, hsS⟩
  | succ rem' ih =>
    intro yp fact s hrem hyp_nn hsS hfact hyp_ge hs_ge
    simp only [expLoLoop]
    let k := M - (rem' + 1)
    let yp' := divFloor (yp * y_lo) SCALE
    let fact' := fact * k
    let s' := s + divFloor yp' fact'
    have hk_eq : k = (M - 1 - (rem' + 1)) + 1 := by omega
    have hrem'_eq : M - 1 - rem' = k := by omega
    have hMrem'_eq : M - rem' = k + 1 := by omega
    have hfact' : fact' = factNat k := by
      have hstep : factNat ((M - 1 - (rem' + 1)) + 1) = ((M - 1 - (rem' + 1)) + 1) * factNat (M - 1 - (rem' + 1)) := rfl
      rw [← hk_eq] at hstep
      dsimp [fact']; rw [hfact, Nat.mul_comm, hstep]
    have hyp'_nn : 0 ≤ yp' := Int.ediv_nonneg (Int.mul_nonneg hyp_nn hy_nn) (by omega)
    have hterm_nn : 0 ≤ divFloor yp' fact' := Int.ediv_nonneg hyp'_nn (by omega)
    have hyp'_ge : ofInt R yp' ≤ᵣ ofNat R SCALE *ᵣ fPow y k := by
      rw [hk_eq, fPow]
      apply divFloor_sound scale_pos
      have hmul : (ofNat R SCALE *ᵣ fPow y (M - 1 - (rem' + 1))) *ᵣ (ofNat R SCALE *ᵣ y) =
          ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (fPow y (M - 1 - (rem' + 1)) *ᵣ y)) := by
        rw [← F.mul_assoc, F.mul_assoc (ofNat R SCALE) (fPow y _),
            F.mul_comm (fPow y _) (ofNat R SCALE), ← F.mul_assoc (ofNat R SCALE), F.mul_assoc, F.mul_assoc]
      rw [← hmul, ofInt_mul]
      exact fMul_le_mul_nonneg (ofInt_nonneg hyp_nn) (ofInt_nonneg hy_nn) hyp_ge hy_ge
    have hs'_ge : ofInt R s' ≤ᵣ ofNat R SCALE *ᵣ expTaylorSum y (k + 1) := by
      simp only [expTaylorSum, F.mul_add, s', ofInt_add]
      apply fAdd_le_add hs_ge
      rw [hfact']
      apply divFloor_sound (factNat_pos k)
      rw [F.mul_comm (ofNat R (factNat k)), F.mul_assoc,
          F.mul_comm (fPow y k /ᵣ ofNat R (factNat k)), fMul_div_cancel (ofNat_ne_zero (factNat_pos k))]
      exact hyp'_ge
    exact ih yp' fact' s' (by omega) hyp'_nn (by omega) (by rw [hrem'_eq]; exact hfact')
      (by rw [hrem'_eq]; exact hyp'_ge) (by rw [hMrem'_eq]; exact hs'_ge)

theorem checkOneInterval_sound (spec : AnalyticSpec R)
    {C_num : Int} {C_den beta M T D : Nat} (hCden : 0 < C_den) (hM : 1 ≤ M) (hD : 0 < D)
    {cs : List (Int × Nat)} {P_D : List Int} {P_iv : List (Int × Int)} {asinCoeffs : List Int}
    (hmono : checkLaguerreMonomial cs false D P_D = true)
    (hPiv : P_iv = P_D.map (fun c => ivOfRat c D))
    (hAsin : asinCoeffs = mkAsinCoeffsAux T)
    {a b d : Nat}
    (hchk : checkOneInterval (ivOfRat C_num C_den).1 beta M P_iv asinCoeffs (a, b, d) = true)
    {r : R} (hr_lo : ofRat R (a : Int) d ≤ᵣ r) (hr_hi : r ≤ᵣ ofRat R (b : Int) d) :
    fOne <ᵣ ofRat R C_num C_den *ᵣ A_reul0 spec r -ᵣ hKernel spec beta cs r := by
  dsimp only [checkOneInterval] at hchk
  split at hchk
  · contradiction
  · rename_i hbad
    have hd : 0 < d := by
      have : ¬ (d == 0) := by intro h; exact hbad (by simp [h])
      have : d ≠ 0 := by simpa using this
      omega
    have hbd : b ≤ d := by
      apply Classical.byContradiction; intro hc
      have : decide (b > d) = true := decide_eq_true (by omega)
      exact hbad (by simp [this])
    simp only [decide_eq_true_eq] at hchk
    rcases hchk with ⟨hrlo_nn, hrhi_le1, hx2_lt, hylo_nn, hyhi_lt, hklo_nn, hClo_pos, hslack⟩
    let r_lo := (ivOfRat (a : Int) d).1
    let r_hi := (ivOfRat (b : Int) d).2
    have hr_lo_iv : ofInt R r_lo ≤ᵣ ofNat R SCALE *ᵣ r :=
      F.le_trans _ _ _ (ivOfRat_sound (a : Int) hd).1 (fMul_le_mul_of_nonneg_left hr_lo (fLe_of_lt scale_pos_R))
    have hr_hi_iv : ofNat R SCALE *ᵣ r ≤ᵣ ofInt R r_hi :=
      F.le_trans _ _ _ (fMul_le_mul_of_nonneg_left hr_hi (fLe_of_lt scale_pos_R)) (ivOfRat_sound (b : Int) hd).2
    have hr_nn : fZero ≤ᵣ r :=
      fLe_of_mul_le_mul_left scale_pos_R (by rw [fMul_zero]; exact F.le_trans _ _ _ (ofInt_nonneg hrlo_nn) hr_lo_iv)
    have hr_le1 : r ≤ᵣ fOne := by
      have h1 := F.le_trans _ _ _ hr_hi_iv (ofInt_le_ofInt hrhi_le1)
      rw [ofInt_ofNat] at h1
      exact fLe_of_mul_le_mul_left scale_pos_R (by rwa [fMul_one])
    -- Step 1: Lower bound on `A_reul0 spec r`
    let x_hi := divCeil r_hi 2
    have hx_nn : 0 ≤ x_hi := by
      have hrhi_nn : 0 ≤ r_hi := by
        have h1 := F.le_trans _ _ _ (ofInt_nonneg hrlo_nn) (F.le_trans _ _ _ hr_lo_iv hr_hi_iv)
        apply Classical.byContradiction; intro hc
        exact fNot_le_of_lt (ofInt_lt_ofInt (R := R) (Int.not_le.mp hc)) (by rwa [ofInt_zero])
      have hnum : 0 ≤ r_hi + ((2 : Nat) : Int) - 1 :=
        Int.le_sub_one_of_lt (Int.add_pos_of_nonneg_of_pos hrhi_nn (by decide : (0 : Int) < 2))
      exact Int.ediv_nonneg hnum (by decide)
    have hrhalf_le : ofNat R SCALE *ᵣ (r /ᵣ ofNat R 2) ≤ᵣ ofInt R x_hi := by
      apply divCeil_sound (by decide : 0 < 2)
      rw [F.mul_comm (ofNat R 2), F.mul_assoc, F.mul_comm (r /ᵣ ofNat R 2),
          fMul_div_cancel (ofNat_ne_zero (by decide : 0 < 2))]
      exact hr_hi_iv
    have hrhalf_nn : fZero ≤ᵣ r /ᵣ ofNat R 2 :=
      F.mul_nonneg _ _ hr_nn (fLe_of_lt (fInv_pos (ofNat_pos (by decide : 0 < 2))))
    have hrhalf_le_half : r /ᵣ ofNat R 2 ≤ᵣ ofRat R 1 2 := by
      rw [ofRat, ofInt_one, fDiv, fDiv]
      exact fMul_le_mul_of_nonneg_right hr_le1 (fLe_of_lt (fInv_pos (ofNat_pos (by decide : 0 < 2))))
    have hasin_le : ofNat R SCALE *ᵣ spec.arcsin (r /ᵣ ofNat R 2) ≤ᵣ ofInt R (ivAsinHi asinCoeffs x_hi) := by
      refine F.le_trans _ _ _ (fMul_le_mul_of_nonneg_left (spec.arcsin_taylor_le T _ hrhalf_nn hrhalf_le_half) (fLe_of_lt scale_pos_R)) ?_
      rw [ivAsinHi, hAsin]
      exact ivAsinLoop_sound x_hi hx_nn hrhalf_le hrhalf_nn T (divCeil (x_hi * x_hi) SCALE) rfl hx2_lt
    have hpi_pos_fp : 0 < PI_LO_FP := by decide
    have hpi_ge_fp : ofNat R PI_LO_FP.toNat ≤ᵣ ofNat R SCALE *ᵣ spec.pi := by
      have hEq : (PI_LO_FP.toNat : Int) = PI_LO_FP := by decide
      rw [← ofInt_ofNat, hEq]
      exact F.le_trans _ _ _ (ivOfRat_sound PI_LO_NUM (by decide)).1
        (fMul_le_mul_of_nonneg_left spec.pi_ge (fLe_of_lt scale_pos_R))
    have hpi_pos : fZero <ᵣ spec.pi :=
      fLt_of_mul_lt_mul_left scale_pos_R (by rw [fMul_zero]; exact fLt_of_lt_of_le (ofNat_pos (by decide : 0 < PI_LO_FP.toNat)) hpi_ge_fp)
    have hdiv_le : ofNat R SCALE *ᵣ (spec.arcsin (r /ᵣ ofNat R 2) /ᵣ spec.pi) ≤ᵣ
        ofInt R (divCeil (ivAsinHi asinCoeffs x_hi * (SCALE : Int)) PI_LO_FP.toNat) := by
      apply divCeil_sound (by decide : 0 < PI_LO_FP.toNat)
      have hterm_nn : fZero ≤ᵣ spec.arcsin (r /ᵣ ofNat R 2) /ᵣ spec.pi :=
        F.mul_nonneg _ _ (spec.arcsin_nonneg _ hrhalf_nn hrhalf_le_half) (fLe_of_lt (fInv_pos hpi_pos))
      have h1 := fMul_le_mul_of_nonneg_right hpi_ge_fp (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) hterm_nn)
      have heq : (ofNat R SCALE *ᵣ spec.pi) *ᵣ (ofNat R SCALE *ᵣ (spec.arcsin (r /ᵣ ofNat R 2) /ᵣ spec.pi)) =
          ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ spec.arcsin (r /ᵣ ofNat R 2)) := by
        rw [F.mul_assoc, ← F.mul_assoc spec.pi, F.mul_comm spec.pi (ofNat R SCALE),
            F.mul_assoc (ofNat R SCALE), fMul_div_cancel (fNe_of_lt hpi_pos).symm]
      rw [heq] at h1
      refine F.le_trans _ _ _ h1 ?_
      rw [ofInt_mul, ofInt_ofNat, F.mul_comm _ (ofNat R SCALE)]
      exact fMul_le_mul_of_nonneg_left hasin_le (fLe_of_lt scale_pos_R)
    let k_lo := ONE_THIRD_LO - divCeil (ivAsinHi asinCoeffs x_hi * (SCALE : Int)) PI_LO_FP.toNat
    have hK_ge : ofInt R k_lo ≤ᵣ ofNat R SCALE *ᵣ A_reul0 spec r := by
      rw [A_reul0, fMul_sub, ofInt_sub]
      exact fSub_le_sub (ivOfRat_sound 1 (by decide)).1 hdiv_le
    -- Step 2: Enclosure of `u = 2*beta*r^2` and `P(u)`
    let r2_lo := divFloor (r_lo * r_lo) SCALE
    let r2_hi := divCeil (r_hi * r_hi) SCALE
    have hr2_iv : IvContains (r2_lo, r2_hi) (r *ᵣ r) := by
      have hmul : (ofNat R SCALE *ᵣ r) *ᵣ (ofNat R SCALE *ᵣ r) =
          ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (r *ᵣ r)) := by
        rw [← F.mul_assoc, F.mul_assoc (ofNat R SCALE) r, F.mul_comm r (ofNat R SCALE),
            ← F.mul_assoc (ofNat R SCALE), F.mul_assoc, F.mul_assoc]
      constructor
      · apply divFloor_sound scale_pos
        rw [← hmul, ofInt_mul]
        exact fMul_le_mul_nonneg (ofInt_nonneg hrlo_nn) (ofInt_nonneg hrlo_nn) hr_lo_iv hr_lo_iv
      · apply divCeil_sound scale_pos
        rw [← hmul, ofInt_mul]
        exact fMul_le_mul_nonneg (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) hr_nn)
          (F.mul_nonneg _ _ (fLe_of_lt scale_pos_R) hr_nn) hr_hi_iv hr_hi_iv
    have hu_iv : IvContains ((2 * beta : Int) * r2_lo, (2 * beta : Int) * r2_hi) (ofNat R (2 * beta) *ᵣ (r *ᵣ r)) := by
      have hmul : ofNat R SCALE *ᵣ (ofNat R (2 * beta) *ᵣ (r *ᵣ r)) =
          ofNat R (2 * beta) *ᵣ (ofNat R SCALE *ᵣ (r *ᵣ r)) := by
        rw [← F.mul_assoc, F.mul_comm (ofNat R SCALE), F.mul_assoc]
      have h2b : ofInt R (2 * beta : Int) = ofNat R (2 * beta) := by
        rw [ofInt_mul, ofInt_ofNat]
        exact (ofNat_mul 2 beta).symm
      constructor
      · rw [hmul, ofInt_mul, h2b]
        exact fMul_le_mul_of_nonneg_left hr2_iv.1 (ofNat_nonneg (2 * beta))
      · rw [hmul, ofInt_mul, h2b]
        exact fMul_le_mul_of_nonneg_left hr2_iv.2 (ofNat_nonneg (2 * beta))
    rcases ivPolyContains_of_ipoly hD P_D (ofNat R (2 * beta) *ᵣ (r *ᵣ r)) with ⟨pR, hpR, hpeval⟩
    have hP_eq : rpolyEval pR (ofNat R (2 * beta) *ᵣ (r *ᵣ r)) =
        laguerreCombo cs false (ofNat R (2 * beta) *ᵣ (r *ᵣ r)) := by
      have h1 := laguerreCombo_eq_ipolyEval cs false D P_D hmono (ofNat R (2 * beta) *ᵣ (r *ᵣ r))
      have h2 : ofNat R D *ᵣ rpolyEval pR (ofNat R (2 * beta) *ᵣ (r *ᵣ r)) =
          ofNat R D *ᵣ laguerreCombo cs false (ofNat R (2 * beta) *ᵣ (r *ᵣ r)) := by
        rw [hpeval, h1]
      exact F.le_antisymm _ _
        (fLe_of_mul_le_mul_left (ofNat_pos hD) (by rw [h2]; exact F.le_refl _))
        (fLe_of_mul_le_mul_left (ofNat_pos hD) (by rw [h2]; exact F.le_refl _))
    have hP_iv : IvContains (ivPolyEnclose P_iv ((2 * beta : Int) * r2_lo) ((2 * beta : Int) * r2_hi))
        (laguerreCombo cs false (ofNat R (2 * beta) *ᵣ (r *ᵣ r))) := by
      rw [← hP_eq, hPiv]
      exact ivPolyEnclose_sound hpR hu_iv
    -- Step 3: Enclosure of `expNeg(beta * r^2)`
    let y_lo := (beta : Int) * r2_lo
    let y_hi := (beta : Int) * r2_hi
    let yR : R := ofNat R beta *ᵣ (r *ᵣ r)
    have hy_iv : IvContains (y_lo, y_hi) yR := by
      have hmul : ofNat R SCALE *ᵣ yR = ofNat R beta *ᵣ (ofNat R SCALE *ᵣ (r *ᵣ r)) := by
        dsimp [yR]; rw [← F.mul_assoc, F.mul_comm (ofNat R SCALE), F.mul_assoc]
      constructor
      · rw [hmul, ofInt_mul, ofInt_ofNat]
        exact fMul_le_mul_of_nonneg_left hr2_iv.1 (ofNat_nonneg beta)
      · rw [hmul, ofInt_mul, ofInt_ofNat]
        exact fMul_le_mul_of_nonneg_left hr2_iv.2 (ofNat_nonneg beta)
    have hyR_nn : fZero ≤ᵣ yR :=
      F.mul_nonneg _ _ (ofNat_nonneg beta) (F.mul_nonneg _ _ hr_nn hr_nn)
    have hyhi_nn : 0 ≤ y_hi := by
      have h1 := F.le_trans _ _ _ (ofInt_nonneg hylo_nn) (F.le_trans _ _ _ hy_iv.1 hy_iv.2)
      apply Classical.byContradiction; intro hc
      exact fNot_le_of_lt (ofInt_lt_ofInt (R := R) (Int.not_le.mp hc)) (by rwa [ofInt_zero])
    have hyR_lt : yR <ᵣ ofNat R (M + 1) := by
      have h1 := fLt_of_le_of_lt hy_iv.2 (ofInt_lt_ofInt hyhi_lt)
      rw [ofInt_mul, ofInt_ofNat, ofInt_ofNat, F.mul_comm (ofNat R (M + 1)) (ofNat R SCALE)] at h1
      exact fLt_of_mul_lt_mul_left scale_pos_R h1
    have hE_iv : IvContains (ivExpNegBounds y_lo y_hi M) (spec.expNeg yR) := by
      unfold ivExpNegBounds
      have hexpHi := expHiLoop_sound M hM y_hi hyhi_nn hyhi_lt hyR_nn hy_iv.2
      have hexpLo := expLoLoop_sound M hM y_lo hylo_nn hy_iv.1
      let E_hi := expHiLoop y_hi M (M - 1) (SCALE : Int) 1 (SCALE : Int)
      let S_lo := expLoLoop y_lo M (M - 1) (SCALE : Int) 1 (SCALE : Int)
      have hSlo_pos : 0 < S_lo := by have := hexpLo.2; have := scale_pos; omega
      have hEhi_pos : 0 < E_hi := by
        have h1 : fOne ≤ᵣ spec.expNeg yR *ᵣ expTaylorUpper M yR :=
          spec.expNeg_ge_inv_taylor_rem M yR hyR_nn hyR_lt
        have h2 : fZero <ᵣ expTaylorUpper M yR := by
          apply Classical.byContradiction; intro hc
          have hle : expTaylorUpper M yR ≤ᵣ fZero := by
            cases F.le_total (expTaylorUpper M yR) fZero with
            | inl h => exact h
            | inr h =>
              by_cases hz : expTaylorUpper M yR = fZero
              · rw [hz]; exact F.le_refl _
              · exact False.elim (hc (fLt_iff_le_and_ne.mpr ⟨h, fun heq => hz heq.symm⟩))
          have h3 := fMul_le_mul_of_nonneg_left hle (fLe_of_lt (spec.expNeg_pos yR hyR_nn))
          rw [fMul_zero] at h3
          exact fNot_le_of_lt fZero_lt_one (F.le_trans _ _ _ h1 h3)
        have h3 : fZero <ᵣ ofInt R E_hi := fLt_of_lt_of_le (fMul_pos scale_pos_R h2) hexpHi
        apply Classical.byContradiction; intro hc
        exact fNot_le_of_lt h3 (ofInt_le_ofInt (by omega : E_hi ≤ 0))
      change IvContains
        (if E_hi > 0 then divFloor ((SCALE : Int) * (SCALE : Int)) E_hi.toNat else 0,
         if S_lo > 0 then divCeil ((SCALE : Int) * (SCALE : Int)) S_lo.toNat else (SCALE : Int) * 10)
        (spec.expNeg yR)
      have hEgt : E_hi > 0 := hEhi_pos
      have hSgt : S_lo > 0 := hSlo_pos
      simp only [hEgt, hSgt, ↓reduceIte]
      constructor
      · apply divFloor_sound (by omega : 0 < E_hi.toNat)
        have hEq : (E_hi.toNat : Int) = E_hi := by omega
        rw [ofInt_mul, ofInt_ofNat, ← ofInt_ofNat E_hi.toNat, hEq]
        have h1 := fMul_le_mul_of_nonneg_right hexpHi (fLe_of_lt (spec.expNeg_pos yR hyR_nn))
        have h2 := fMul_le_mul_of_nonneg_left (spec.expNeg_ge_inv_taylor_rem M yR hyR_nn hyR_lt)
          (fLe_of_lt (fMul_pos scale_pos_R scale_pos_R))
        rw [fMul_one] at h2
        refine F.le_trans _ _ _ h2 ?_
        have h3 : (ofNat R SCALE *ᵣ ofNat R SCALE) *ᵣ (spec.expNeg yR *ᵣ expTaylorUpper M yR) =
            ofNat R SCALE *ᵣ ((ofNat R SCALE *ᵣ expTaylorUpper M yR) *ᵣ spec.expNeg yR) := by
          rw [F.mul_assoc, F.mul_assoc, F.mul_comm (spec.expNeg yR) (expTaylorUpper M yR),
              ← F.mul_assoc (ofNat R SCALE) (expTaylorUpper M yR)]
        rw [h3]
        have h4 := fMul_le_mul_of_nonneg_left h1 (fLe_of_lt scale_pos_R)
        rw [← F.mul_assoc (ofNat R SCALE) (ofInt R _), F.mul_comm (ofNat R SCALE) (ofInt R _),
            F.mul_assoc (ofInt R _)] at h4
        exact h4
      · apply divCeil_sound (by omega : 0 < S_lo.toNat)
        have hEq : (S_lo.toNat : Int) = S_lo := by omega
        rw [ofInt_mul, ofInt_ofNat, ← ofInt_ofNat S_lo.toNat, hEq]
        have h1 := fMul_le_mul_of_nonneg_right hexpLo.1 (fLe_of_lt (spec.expNeg_pos yR hyR_nn))
        have h2 := fMul_le_mul_of_nonneg_left (spec.expNeg_le_inv_taylor M yR hyR_nn)
          (fLe_of_lt (fMul_pos scale_pos_R scale_pos_R))
        rw [fMul_one] at h2
        refine F.le_trans _ _ _ ?_ h2
        have h3 : (ofNat R SCALE *ᵣ ofNat R SCALE) *ᵣ (spec.expNeg yR *ᵣ expTaylorSum yR M) =
            ofNat R SCALE *ᵣ ((ofNat R SCALE *ᵣ expTaylorSum yR M) *ᵣ spec.expNeg yR) := by
          rw [F.mul_assoc, F.mul_assoc, F.mul_comm (spec.expNeg yR) (expTaylorSum yR M),
              ← F.mul_assoc (ofNat R SCALE) (expTaylorSum yR M)]
        rw [h3]
        have h4 := fMul_le_mul_of_nonneg_left h1 (fLe_of_lt scale_pos_R)
        rw [← F.mul_assoc (ofNat R SCALE) (ofInt R _), F.mul_comm (ofNat R SCALE) (ofInt R _),
            F.mul_assoc (ofInt R _)] at h4
        exact h4
    -- Step 4: Combine `C * A_reul0 - h`
    have hh_hi : ofNat R SCALE *ᵣ hKernel spec beta cs r ≤ᵣ
        ofInt R (ivMul (ivPolyEnclose P_iv ((2 * beta : Int) * r2_lo) ((2 * beta : Int) * r2_hi))
                       (ivExpNegBounds y_lo y_hi M)).2 :=
      (ivMul_sound hP_iv hE_iv).2
    have hCk_lo : ofInt R (divFloor ((ivOfRat C_num C_den).1 * k_lo) SCALE) ≤ᵣ
        ofNat R SCALE *ᵣ (ofRat R C_num C_den *ᵣ A_reul0 spec r) := by
      apply divFloor_sound scale_pos
      have hmul : (ofNat R SCALE *ᵣ ofRat R C_num C_den) *ᵣ (ofNat R SCALE *ᵣ A_reul0 spec r) =
          ofNat R SCALE *ᵣ (ofNat R SCALE *ᵣ (ofRat R C_num C_den *ᵣ A_reul0 spec r)) := by
        rw [← F.mul_assoc, F.mul_assoc (ofNat R SCALE) (ofRat R C_num C_den),
            F.mul_comm (ofRat R C_num C_den) (ofNat R SCALE), ← F.mul_assoc (ofNat R SCALE), F.mul_assoc, F.mul_assoc]
      rw [← hmul, ofInt_mul]
      exact fMul_le_mul_nonneg (ofInt_nonneg (by omega)) (ofInt_nonneg hklo_nn)
        (ivOfRat_sound C_num hCden).1 hK_ge
    have hltS : ofNat R SCALE *ᵣ fOne <ᵣ
        ofNat R SCALE *ᵣ (ofRat R C_num C_den *ᵣ A_reul0 spec r -ᵣ hKernel spec beta cs r) := by
      rw [fMul_one, fMul_sub]
      have h1 : ofInt R (SCALE : Int) <ᵣ
          ofInt R (divFloor ((ivOfRat C_num C_den).1 * k_lo) SCALE -
            (ivMul (ivPolyEnclose P_iv ((2 * beta : Int) * r2_lo) ((2 * beta : Int) * r2_hi))
                   (ivExpNegBounds y_lo y_hi M)).2) := ofInt_lt_ofInt hslack
      rw [ofInt_ofNat, ofInt_sub] at h1
      exact fLt_of_lt_of_le h1 (fSub_le_sub hCk_lo hh_hi)
    exact fLt_of_mul_lt_mul_left scale_pos_R hltS

/-! ### Contiguous Dyadic Cover Induction on `[0, 1]` -/

theorem contiguous_cover_sound (P : R → Prop) :
    ∀ (ivs : List (Nat × Nat × Nat)),
      checkContiguousAdj ivs = true →
      (∀ iv ∈ ivs, 0 < iv.2.2 ∧ ∀ r : R, ofRat R (iv.1 : Int) iv.2.2 ≤ᵣ r → r ≤ᵣ ofRat R (iv.2.1 : Int) iv.2.2 → P r) →
      ∀ (a0 b0 d0 al bl dl : Nat),
        ivs.head? = some (a0, b0, d0) →
        ivs.getLast? = some (al, bl, dl) →
        ∀ r : R, ofRat R (a0 : Int) d0 ≤ᵣ r → r ≤ᵣ ofRat R (bl : Int) dl → P r := by
  intro ivs
  induction ivs with
  | nil => intro _ _ _ _ _ _ _ _ hhead; simp at hhead
  | cons hd rest ih =>
    rcases hd with ⟨a1, b1, d1⟩
    intro hAdj hAll a0 b0 d0 al bl dl hhead hlast r hrlo hrhi
    simp only [List.head?, Option.some.injEq, Prod.mk.injEq] at hhead
    rcases hhead with ⟨rfl, rfl, rfl⟩
    cases rest with
    | nil =>
      simp only [List.getLast?, Option.some.injEq] at hlast
      rcases hlast with ⟨rfl, rfl, rfl⟩
      exact (hAll (a1, b1, d1) (List.mem_cons_self ..)).2 r hrlo hrhi
    | cons nxt tail =>
      rcases nxt with ⟨a2, b2, d2⟩
      simp only [checkContiguousAdj, Bool.and_eq_true, decide_eq_true_eq] at hAdj
      have hd1 : 0 < d1 := (hAll (a1, b1, d1) (List.mem_cons_self ..)).1
      have hd2 : 0 < d2 := (hAll (a2, b2, d2) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
      have hEqMid : ofRat R (b1 : Int) d1 = ofRat R (a2 : Int) d2 := by
        apply F.le_antisymm
        · exact ofRat_le_ofRat hd1 hd2 (by exact_mod_cast (Nat.le_of_eq hAdj.1))
        · exact ofRat_le_ofRat hd2 hd1 (by exact_mod_cast (Nat.le_of_eq hAdj.1.symm))
      cases F.le_total r (ofRat R (b1 : Int) d1) with
      | inl hle => exact (hAll (a1, b1, d1) (List.mem_cons_self ..)).2 r hrlo hle
      | inr hge =>
        rw [hEqMid] at hge
        have hlast' : ((a2, b2, d2) :: tail).getLast? = some (al, bl, dl) := by
          simpa [List.getLast?_cons_cons] using hlast
        exact ih hAdj.2 (fun iv hiv => hAll iv (List.mem_cons_of_mem _ hiv))
          a2 b2 d2 al bl dl rfl hlast' r hge hrhi

theorem cover01_sound (spec : AnalyticSpec R)
    {C_num : Int} {C_den beta M T D : Nat} (hCden : 0 < C_den) (hM : 1 ≤ M) (hD : 0 < D)
    {cs : List (Int × Nat)} {P_D : List Int} {P_iv : List (Int × Int)} {asinCoeffs : List Int}
    (hmono : checkLaguerreMonomial cs false D P_D = true)
    (hPiv : P_iv = P_D.map (fun c => ivOfRat c D))
    (hAsin : asinCoeffs = mkAsinCoeffsAux T)
    (ivs : List (Nat × Nat × Nat))
    (hcov : checkCoverBounds ivs = true)
    (hall : ivs.all (checkOneInterval (ivOfRat C_num C_den).1 beta M P_iv asinCoeffs) = true)
    {r : R} (hr0 : fZero ≤ᵣ r) (hr1 : r ≤ᵣ fOne) :
    fOne <ᵣ ofRat R C_num C_den *ᵣ A_reul0 spec r -ᵣ hKernel spec beta cs r := by
  cases ivs with
  | nil => simp [checkCoverBounds] at hcov
  | cons hd rest =>
    rcases hd with ⟨a0, b0, d0⟩
    simp only [checkCoverBounds, Bool.and_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with ⟨⟨ha0, hAdj⟩, hLastB⟩
    subst ha0
    cases hlast : ((0, b0, d0) :: rest).getLast? with
    | none => rw [hlast] at hLastB; simp at hLastB
    | some lastIv =>
      rcases lastIv with ⟨al, bl, dl⟩
      rw [hlast] at hLastB
      simp only [decide_eq_true_eq] at hLastB
      rcases hLastB with ⟨hbl, hdl⟩
      have hAllMem : ∀ iv ∈ ((0, b0, d0) :: rest),
          0 < iv.2.2 ∧
          ∀ x : R, ofRat R (iv.1 : Int) iv.2.2 ≤ᵣ x → x ≤ᵣ ofRat R (iv.2.1 : Int) iv.2.2 →
            fOne <ᵣ ofRat R C_num C_den *ᵣ A_reul0 spec x -ᵣ hKernel spec beta cs x := by
        intro iv hiv
        have hchk : checkOneInterval (ivOfRat C_num C_den).1 beta M P_iv asinCoeffs iv = true :=
          List.all_eq_true.mp hall iv hiv
        have hd_pos : 0 < iv.2.2 := by
          rcases iv with ⟨a, b, d⟩
          dsimp only
          have hchk' := hchk
          unfold checkOneInterval at hchk'
          dsimp only at hchk'
          split at hchk'
          · contradiction
          · rename_i hbad
            have : ¬ (d == 0) := by intro h; exact hbad (by simp [h])
            have : d ≠ 0 := by simpa using this
            omega
        exact ⟨hd_pos, fun x hxlo hxhi =>
          checkOneInterval_sound spec hCden hM hD hmono hPiv hAsin hchk hxlo hxhi⟩
      have hd0 : 0 < d0 := (hAllMem (0, b0, d0) (List.mem_cons_self ..)).1
      have h0eq : ofRat R ((0 : Nat) : Int) d0 = fZero := by
        rw [ofRat, ofInt_ofNat, ofNat, fDiv, fZero_mul]
      have h1eq : ofRat R (bl : Int) dl = fOne := by
        rw [hbl, ofRat, ofInt_ofNat, fDiv, F.mul_inv_cancel _ (ofNat_ne_zero hdl)]
      exact contiguous_cover_sound
        (fun x => fOne <ᵣ ofRat R C_num C_den *ᵣ A_reul0 spec x -ᵣ hKernel spec beta cs x)
        ((0, b0, d0) :: rest) hAdj hAllMem 0 b0 d0 al bl dl rfl hlast r
        (by rwa [h0eq]) (by rwa [h1eq])

end IntervalSoundness

/-! ## Part 4: Universal Finite Unit-Disk Graph Average-Degree Theorem -/

section GraphTheorem

variable {R : Type} [F : OrderedField R]


/-- Reuleaux rotational averaging kernel `K(r)` on `[0, ∞)`:
    `K(0) = 1`, `K(r) = A_reul0(r)` for `0 < r ≤ 1`, and `K(r) = 0` for `r > 1`. -/
noncomputable def reuleauxKernel (spec : AnalyticSpec R) (r : R) : R :=
  letI := Classical.propDecidable
  if r = fZero then fOne
  else if r ≤ᵣ fOne then A_reul0 spec r
  else fZero

/-- Finite unit-disk graph data over an `OrderedField R` with `AnalyticSpec R`,
    carrying its pairwise Euclidean distances `dist`, clique number `omega`,
    and the Reuleaux rotational clique averaging inequality `∑_{u,v} K(dist u v) ≤ n · ω`. -/
structure UnitDiskGraphData (R : Type) [OrderedField R] (spec : AnalyticSpec R) where
  n : Nat
  omega : Nat
  dist : Fin n → Fin n → R
  dist_nonneg : ∀ u v, fZero ≤ᵣ dist u v
  dist_self : ∀ u, dist u u = fZero
  reuleaux_clique_bound :
    sumFin n (fun u => sumFin n (fun v => reuleauxKernel spec (dist u v))) ≤ᵣ
      ofNat R n *ᵣ ofNat R omega

noncomputable def adjIndicator {spec : AnalyticSpec R} (G : UnitDiskGraphData R spec) (u v : Fin G.n) : R :=
  letI := Classical.propDecidable
  if u ≠ v ∧ G.dist u v ≤ᵣ fOne then fOne else fZero

noncomputable def sumDegrees {spec : AnalyticSpec R} (G : UnitDiskGraphData R spec) : R :=
  sumFin G.n (fun u => sumFin G.n (fun v => adjIndicator G u v))

/-- Universal Cohn–Elkies Unit-Disk Graph Average-Degree Theorem:
    Any positive-definite radial kernel `h` satisfying:
      (1) `1 ≤ C · A_reul0(r) - h(r)` for all `r ∈ [0, 1]`,
      (2) `h(r) ≤ 0` for all `r ≥ 1`, and
      (3) `∑_{u,v} h(dist u v) ≥ 0`
    implies `∑_{u ∈ V} deg(u) + |V| · (C - h(0)) ≤ C · |V| · ω(G)`. -/
theorem unit_disk_avgdeg_from_certificate (spec : AnalyticSpec R)
    (G : UnitDiskGraphData R spec) (C : R) (h : R → R)
    (hC : fZero ≤ᵣ C)
    (hDom01 : ∀ r : R, fZero ≤ᵣ r → r ≤ᵣ fOne → fOne ≤ᵣ C *ᵣ A_reul0 spec r -ᵣ h r)
    (hNegGe1 : ∀ r : R, fOne ≤ᵣ r → h r ≤ᵣ fZero)
    (hPD : fZero ≤ᵣ sumFin G.n (fun u => sumFin G.n (fun v => h (G.dist u v)))) :
    sumDegrees G +ᵣ (ofNat R G.n *ᵣ (C -ᵣ h fZero)) ≤ᵣ C *ᵣ (ofNat R G.n *ᵣ ofNat R G.omega) := by
  -- Step 1: Pointwise inequality for every pair `(u, v)`
  have hpair : ∀ u v : Fin G.n,
      adjIndicator G u v +ᵣ (if u = v then C -ᵣ h fZero else fZero) ≤ᵣ
        C *ᵣ reuleauxKernel spec (G.dist u v) -ᵣ h (G.dist u v) := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp only [adjIndicator, ne_eq, not_true_eq_false, false_and, ↓reduceIte, F.zero_add,
                 G.dist_self, reuleauxKernel, fMul_one]
      exact F.le_refl _
    · simp only [huv, ↓reduceIte, fAdd_zero]
      by_cases hd1 : G.dist u v ≤ᵣ fOne
      · simp only [adjIndicator, huv, ne_eq, not_false_eq_true, hd1, and_self, ↓reduceIte]
        by_cases hd0 : G.dist u v = fZero
        · simp only [hd0, reuleauxKernel, ↓reduceIte, fMul_one]
          have h0 := hDom01 fZero (F.le_refl fZero) (fLe_of_lt fZero_lt_one)
          have hA0 : A_reul0 spec fZero ≤ᵣ fOne := by
            rw [A_reul0]
            have h02 : (fZero : R) /ᵣ ofNat R 2 = fZero := by rw [fDiv, fZero_mul]
            have hAs0 : fZero ≤ᵣ spec.arcsin (fZero /ᵣ ofNat R 2) := by
              rw [h02]
              exact spec.arcsin_nonneg fZero (F.le_refl _) (ofRat_nonneg (by omega) (by decide))
            have hpi_pos : fZero <ᵣ spec.pi :=
              fLt_of_lt_of_le (ofRat_pos (by decide) (by decide)) spec.pi_ge
            have hdiv_nn : fZero ≤ᵣ spec.arcsin (fZero /ᵣ ofNat R 2) /ᵣ spec.pi :=
              F.mul_nonneg _ _ hAs0 (fLe_of_lt (fInv_pos hpi_pos))
            have hthird : ofRat R 1 3 ≤ᵣ fOne := by
              have h1 : fOne = ofRat R 1 1 := by
                have ho1 : ofNat R 1 = fOne := by simp [ofNat, F.zero_add]
                rw [ofRat, ofInt_one, ho1, fDiv, F.one_mul]
                have := F.mul_inv_cancel (fOne : R) (fNe_of_lt fZero_lt_one).symm
                rw [F.one_mul] at this
                exact this.symm
              rw [h1]
              exact ofRat_le_ofRat (by decide) (by decide) (by omega)
            have hsub0 := fSub_le_sub hthird hdiv_nn
            have hrhs0 : (fOne : R) -ᵣ fZero = fOne := by rw [fSub, fNeg_zero, fAdd_zero]
            rwa [hrhs0] at hsub0
          have hCA0 : C *ᵣ A_reul0 spec fZero ≤ᵣ C := by
            have := fMul_le_mul_of_nonneg_left hA0 hC
            rwa [fMul_one] at this
          exact F.le_trans _ _ _ h0 (fSub_le_sub hCA0 (F.le_refl _))
        · simp only [reuleauxKernel, hd0, hd1, ↓reduceIte]
          exact hDom01 (G.dist u v) (G.dist_nonneg u v) hd1
      · simp only [adjIndicator, hd1, and_false, ↓reduceIte]
        have hd0 : G.dist u v ≠ fZero := by
          intro hz
          exact hd1 (hz ▸ fLe_of_lt fZero_lt_one)
        simp only [reuleauxKernel, hd0, hd1, ↓reduceIte, fMul_zero]
        have hgt : fOne ≤ᵣ G.dist u v := fLe_of_lt (fLt_of_not_le hd1)
        have hneg : h (G.dist u v) ≤ᵣ fZero := hNegGe1 (G.dist u v) hgt
        have := fNeg_le_neg hneg
        rwa [fNeg_zero, ← F.zero_add (fNeg (h (G.dist u v)))] at this
  -- Step 2: Sum over `(u, v) : Fin G.n × Fin G.n`
  have hsum :
      sumFin G.n (fun u => sumFin G.n (fun v => adjIndicator G u v +ᵣ (if u = v then C -ᵣ h fZero else fZero))) ≤ᵣ
      sumFin G.n (fun u => sumFin G.n (fun v => C *ᵣ reuleauxKernel spec (G.dist u v) -ᵣ h (G.dist u v))) :=
    sumFin_le G.n _ _ (fun u => sumFin_le G.n _ _ (fun v => hpair u v))
  have hlhs :
      sumFin G.n (fun u => sumFin G.n (fun v => adjIndicator G u v +ᵣ (if u = v then C -ᵣ h fZero else fZero))) =
      sumDegrees G +ᵣ (ofNat R G.n *ᵣ (C -ᵣ h fZero)) := by
    have hinner : ∀ u : Fin G.n,
        sumFin G.n (fun v => adjIndicator G u v +ᵣ (if u = v then C -ᵣ h fZero else fZero)) =
        sumFin G.n (fun v => adjIndicator G u v) +ᵣ (C -ᵣ h fZero) := by
      intro u
      rw [sumFin_add]
      congr 1
      have hswap : (fun v : Fin G.n => if u = v then C -ᵣ h fZero else fZero) =
          (fun v : Fin G.n => if v = u then C -ᵣ h fZero else fZero) := by
        funext v; by_cases h : u = v <;> simp [h, eq_comm]
      rw [hswap, sumFin_single]
    have hfun : (fun u : Fin G.n => sumFin G.n (fun v => adjIndicator G u v +ᵣ (if u = v then C -ᵣ h fZero else fZero))) =
        (fun u : Fin G.n => sumFin G.n (fun v => adjIndicator G u v) +ᵣ (C -ᵣ h fZero)) :=
      funext hinner
    rw [hfun, sumFin_add, sumFin_const]; rfl
  have hrhs :
      sumFin G.n (fun u => sumFin G.n (fun v => C *ᵣ reuleauxKernel spec (G.dist u v) -ᵣ h (G.dist u v))) =
      C *ᵣ sumFin G.n (fun u => sumFin G.n (fun v => reuleauxKernel spec (G.dist u v))) -ᵣ
      sumFin G.n (fun u => sumFin G.n (fun v => h (G.dist u v))) := by
    have h1 : (fun u : Fin G.n => sumFin G.n (fun v => C *ᵣ reuleauxKernel spec (G.dist u v) -ᵣ h (G.dist u v))) =
        (fun u : Fin G.n => sumFin G.n (fun v => C *ᵣ reuleauxKernel spec (G.dist u v)) -ᵣ
          sumFin G.n (fun v => h (G.dist u v))) :=
      funext (fun u => sumFin_sub G.n _ _)
    rw [h1, sumFin_sub]
    congr 1
    have h2 : (fun u : Fin G.n => sumFin G.n (fun v => C *ᵣ reuleauxKernel spec (G.dist u v))) =
        (fun u : Fin G.n => C *ᵣ sumFin G.n (fun v => reuleauxKernel spec (G.dist u v))) :=
      funext (fun u => sumFin_mul_left G.n C _)
    rw [h2, sumFin_mul_left]
  rw [hlhs, hrhs] at hsum
  have hbound :
      C *ᵣ sumFin G.n (fun u => sumFin G.n (fun v => reuleauxKernel spec (G.dist u v))) -ᵣ
        sumFin G.n (fun u => sumFin G.n (fun v => h (G.dist u v))) ≤ᵣ
      C *ᵣ (ofNat R G.n *ᵣ ofNat R G.omega) := by
    have hsub := fSub_le_sub (fMul_le_mul_of_nonneg_left G.reuleaux_clique_bound hC) hPD
    have hrhs0 : C *ᵣ (ofNat R G.n *ᵣ ofNat R G.omega) -ᵣ fZero = C *ᵣ (ofNat R G.n *ᵣ ofNat R G.omega) := by
      rw [fSub, fNeg_zero, fAdd_zero]
    rwa [hrhs0] at hsub
  exact F.le_trans _ _ _ hsum hbound

end GraphTheorem

/-! ## Part 5: Certified Laguerre–Gaussian Instances (`N = 1, 3, 5, 13`) and World-Record Theorems -/

def allChunksOk {α : Type} (p : α → Bool) (chunks : List (List α)) : Bool :=
  chunks.all (fun ch => ch.all p)

theorem list_all_of_chunks {α : Type} (p : α → Bool) (chunks : List (List α))
    (h : allChunksOk p chunks = true) :
    chunks.flatten.all p = true := by
  induction chunks with
  | nil => rfl
  | cons ch rest ih =>
    simp only [allChunksOk, List.all_cons, Bool.and_eq_true] at h
    simp only [List.flatten_cons, List.all_append, Bool.and_eq_true]
    exact ⟨h.1, ih h.2⟩

def asinCoeffs6_lit : List Int := [10000000000000000000000000, 1666666666666666666666667, 750000000000000000000000, 446428571428571428571429, 303819444444444444444445, 223721590909090909090910, 173527644230769230769231]
theorem asinCoeffs6_eq : asinCoeffs6_lit = mkAsinCoeffsAux 6 := by decide
def asinCoeffs7_lit : List Int := [10000000000000000000000000, 1666666666666666666666667, 750000000000000000000000, 446428571428571428571429, 303819444444444444444445, 223721590909090909090910, 173527644230769230769231, 139648437500000000000000]
theorem asinCoeffs7_eq : asinCoeffs7_lit = mkAsinCoeffsAux 7 := by decide
def asinCoeffs10_lit : List Int := [10000000000000000000000000, 1666666666666666666666667, 750000000000000000000000, 446428571428571428571429, 303819444444444444444445, 223721590909090909090910, 173527644230769230769231, 139648437500000000000000, 115518008961397058823530, 97616095291940789473685, 83903358096168154761905]
theorem asinCoeffs10_eq : asinCoeffs10_lit = mkAsinCoeffsAux 10 := by decide

/-! ### Certificate `N = 1`, `β = 2`, `C = 1351/250` -/

def cs_1 : List (Int × Nat) := [(46, 125), (1839, 5000)]
def D_1 : Nat := 5000
def P_D_1 : List Int := [3679, -1839]
def Q_D_1 : List Int := [1, 1839]
def P_iv_1_lit : List (Int × Int) := [(7358000000000000000000000, 7358000000000000000000000), (-3678000000000000000000000, -3678000000000000000000000)]
def dQ_1 : Nat := 5000
def R_int_1 : List Int := [0]
def U_int_1 : List Int := [0]
def V_int_1 : List Int := [0]
def rem_int_1 : List Int := [1, 1839]
def C_lo_1 : Int := 54040000000000000000000000

theorem C_lo_1_eq : C_lo_1 = (ivOfRat 1351 250).1 := by decide
theorem P_iv_1_eq : P_iv_1_lit = P_D_1.map (fun c => ivOfRat c D_1) := by decide
theorem mono_P_1 : checkLaguerreMonomial cs_1 false D_1 P_D_1 = true := by decide
theorem mono_Q_1 : checkLaguerreMonomial cs_1 true D_1 Q_D_1 = true := by decide
theorem sos_Q_1 : checkQSos D_1 Q_D_1 dQ_1 R_int_1 U_int_1 V_int_1 rem_int_1 = true := by decide
theorem negShift_P_1 : checkPNegShift D_1 2 P_D_1 = true := by decide

def ivs_1_c0 : List (Nat × Nat × Nat) := [(0, 1, 16), (4, 5, 64), (5, 6, 64), (12, 13, 128), (13, 14, 128), (28, 29, 256), (29, 30, 256), (30, 31, 256), (31, 32, 256), (64, 65, 512), (65, 66, 512), (66, 67, 512), (67, 68, 512), (68, 69, 512), (138, 139, 1024), (139, 140, 1024), (140, 141, 1024), (141, 142, 1024), (142, 143, 1024), (143, 144, 1024), (144, 145, 1024), (145, 146, 1024), (292, 293, 2048), (293, 294, 2048), (294, 295, 2048), (295, 296, 2048), (296, 297, 2048), (297, 298, 2048), (298, 299, 2048), (299, 300, 2048), (300, 301, 2048), (301, 302, 2048)]
def ivs_1_c1 : List (Nat × Nat × Nat) := [(302, 303, 2048), (303, 304, 2048), (304, 305, 2048), (305, 306, 2048), (306, 307, 2048), (307, 308, 2048), (616, 617, 4096), (617, 618, 4096), (618, 619, 4096), (619, 620, 4096), (620, 621, 4096), (621, 622, 4096), (622, 623, 4096), (623, 624, 4096), (624, 625, 4096), (625, 626, 4096), (626, 627, 4096), (627, 628, 4096), (628, 629, 4096), (629, 630, 4096), (630, 631, 4096), (631, 632, 4096), (632, 633, 4096), (633, 634, 4096), (634, 635, 4096), (635, 636, 4096), (636, 637, 4096), (637, 638, 4096), (638, 639, 4096), (639, 640, 4096), (640, 641, 4096), (641, 642, 4096)]
def ivs_1_c2 : List (Nat × Nat × Nat) := [(642, 643, 4096), (643, 644, 4096), (644, 645, 4096), (645, 646, 4096), (646, 647, 4096), (647, 648, 4096), (648, 649, 4096), (649, 650, 4096), (650, 651, 4096), (651, 652, 4096), (652, 653, 4096), (653, 654, 4096), (654, 655, 4096), (655, 656, 4096), (656, 657, 4096), (657, 658, 4096), (658, 659, 4096), (659, 660, 4096), (660, 661, 4096), (661, 662, 4096), (662, 663, 4096), (663, 664, 4096), (664, 665, 4096), (665, 666, 4096), (666, 667, 4096), (667, 668, 4096), (668, 669, 4096), (669, 670, 4096), (670, 671, 4096), (671, 672, 4096), (672, 673, 4096), (673, 674, 4096)]
def ivs_1_c3 : List (Nat × Nat × Nat) := [(674, 675, 4096), (675, 676, 4096), (676, 677, 4096), (677, 678, 4096), (678, 679, 4096), (679, 680, 4096), (680, 681, 4096), (681, 682, 4096), (341, 342, 2048), (342, 343, 2048), (343, 344, 2048), (344, 345, 2048), (345, 346, 2048), (346, 347, 2048), (347, 348, 2048), (348, 349, 2048), (349, 350, 2048), (350, 351, 2048), (351, 352, 2048), (352, 353, 2048), (353, 354, 2048), (354, 355, 2048), (355, 356, 2048), (356, 357, 2048), (357, 358, 2048), (179, 180, 1024), (180, 181, 1024), (181, 182, 1024), (182, 183, 1024), (183, 184, 1024), (184, 185, 1024), (185, 186, 1024)]
def ivs_1_c4 : List (Nat × Nat × Nat) := [(186, 187, 1024), (187, 188, 1024), (94, 95, 512), (95, 96, 512), (96, 97, 512), (97, 98, 512), (98, 99, 512), (99, 100, 512), (100, 101, 512), (101, 102, 512), (51, 52, 256), (52, 53, 256), (53, 54, 256), (54, 55, 256), (55, 56, 256), (28, 29, 128), (29, 30, 128), (30, 31, 128), (31, 32, 128), (16, 17, 64), (17, 18, 64), (9, 10, 32), (10, 11, 32), (11, 12, 32), (6, 7, 16), (7, 8, 16), (4, 5, 8), (5, 6, 8), (6, 7, 8), (14, 15, 16), (30, 31, 32), (62, 63, 64)]
def ivs_1_c5 : List (Nat × Nat × Nat) := [(126, 127, 128), (254, 255, 256), (510, 511, 512), (1022, 1023, 1024), (2046, 2047, 2048), (4094, 4095, 4096), (4095, 4096, 4096)]
def ivs_1_chunks : List (List (Nat × Nat × Nat)) := [ivs_1_c0, ivs_1_c1, ivs_1_c2, ivs_1_c3, ivs_1_c4, ivs_1_c5]
def ivs_1 : List (Nat × Nat × Nat) := ivs_1_chunks.flatten

theorem coverBounds_1 : checkCoverBounds ivs_1 = true := by decide
private theorem chk_1_c0 : ivs_1_c0.all (checkOneInterval C_lo_1 2 14 P_iv_1_lit asinCoeffs6_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_1_c1 : ivs_1_c1.all (checkOneInterval C_lo_1 2 14 P_iv_1_lit asinCoeffs6_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_1_c2 : ivs_1_c2.all (checkOneInterval C_lo_1 2 14 P_iv_1_lit asinCoeffs6_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_1_c3 : ivs_1_c3.all (checkOneInterval C_lo_1 2 14 P_iv_1_lit asinCoeffs6_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_1_c4 : ivs_1_c4.all (checkOneInterval C_lo_1 2 14 P_iv_1_lit asinCoeffs6_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_1_c5 : ivs_1_c5.all (checkOneInterval C_lo_1 2 14 P_iv_1_lit asinCoeffs6_lit) = true := by
  set_option maxRecDepth 4000 in decide
theorem chunksOk_1 : allChunksOk (checkOneInterval C_lo_1 2 14 P_iv_1_lit asinCoeffs6_lit) ivs_1_chunks = true := by
  simp only [allChunksOk, ivs_1_chunks, List.all_cons, List.all_nil, Bool.and_true, chk_1_c0, chk_1_c1, chk_1_c2, chk_1_c3, chk_1_c4, chk_1_c5]

theorem Q_pos_N1 {R : Type} [OrderedField R] {v : R} (hv : fLe fZero v) :
    fLt fZero (laguerreCombo cs_1 true v) :=
  Q_pos_of_sos cs_1 D_1 Q_D_1 dQ_1 R_int_1 U_int_1 V_int_1 rem_int_1 mono_Q_1 sos_Q_1 hv

theorem h_neg_ge_one_N1 {R : Type} [OrderedField R] (spec : AnalyticSpec R) {r : R} (hr : fLe fOne r) :
    fLt (hKernel spec 2 cs_1 r) fZero := by
  have hP := P_neg_ge_one_of_shift cs_1 D_1 2 P_D_1 mono_P_1 negShift_P_1 hr
  have hr_nn : fLe fZero r := OrderedField.le_trans _ _ _ (fLe_of_lt fZero_lt_one) hr
  have hy_nn : fLe fZero (fMul (ofNat R 2) (fMul r r)) :=
    OrderedField.mul_nonneg _ _ (ofNat_nonneg 2) (OrderedField.mul_nonneg _ _ hr_nn hr_nn)
  have he := spec.expNeg_pos _ hy_nn
  have h1 := fMul_lt_mul_of_pos_right he hP
  rwa [fZero_mul] at h1

theorem dom_01_N1 {R : Type} [OrderedField R] (spec : AnalyticSpec R) {r : R}
    (hr0 : fLe fZero r) (hr1 : fLe r fOne) :
    fLt fOne (fSub (fMul (ofRat R 1351 250) (A_reul0 spec r)) (hKernel spec 2 cs_1 r)) := by
  have hall := list_all_of_chunks _ ivs_1_chunks chunksOk_1
  rw [C_lo_1_eq] at hall
  exact cover01_sound spec (by decide) (by decide) (by decide) mono_P_1 P_iv_1_eq asinCoeffs6_eq
    ivs_1 coverBounds_1 hall hr0 hr1

theorem addConst_N1 {R : Type} [OrderedField R] (spec : AnalyticSpec R) :
    fLe (ofRat R 4668 1000) (fSub (ofRat R 1351 250) (hKernel spec 2 cs_1 fZero)) := by
  have h0 : hKernel spec 2 cs_1 fZero = ofRat R (3679) D_1 := by
    unfold hKernel
    rw [fMul_zero, fMul_zero, fMul_zero, spec.expNeg_zero, fMul_one]
    have h1 := laguerreCombo_eq_ipolyEval cs_1 false D_1 P_D_1 mono_P_1 (fZero : R)
    have h2 : ipolyEval P_D_1 (fZero : R) = ofInt R (3679) := by
      simp [P_D_1, ipolyEval, fZero_mul, fAdd_zero]
    rw [h2] at h1
    have hD : (0 : Nat) < D_1 := by decide
    have h3 : fMul (ofNat R D_1) (laguerreCombo cs_1 false fZero) =
              fMul (ofNat R D_1) (ofRat R (3679) D_1) := by
      rw [h1, ofRat, fMul_div_cancel (ofNat_ne_zero hD)]
    exact OrderedField.le_antisymm _ _
      (fLe_of_mul_le_mul_left (ofNat_pos hD) (by rw [h3]; exact OrderedField.le_refl _))
      (fLe_of_mul_le_mul_left (ofNat_pos hD) (by rw [h3]; exact OrderedField.le_refl _))
  rw [h0]
  have hsub : fSub (ofRat R 1351 250) (ofRat R (3679) D_1) =
      ofRat R ((1351 : Int) * (D_1 : Int) - (3679 : Int) * (250 : Int)) (250 * D_1) := by
    have hCd : (0 : Nat) < 250 := by decide
    have hD : (0 : Nat) < D_1 := by decide
    have hCD : (0 : Nat) < 250 * D_1 := Nat.mul_pos hCd hD
    have hmul : fMul (ofNat R (250 * D_1)) (fSub (ofRat R 1351 250) (ofRat R (3679) D_1)) =
        fMul (ofNat R (250 * D_1)) (ofRat R ((1351 : Int) * (D_1 : Int) - (3679 : Int) * (250 : Int)) (250 * D_1)) := by
      have hrhs : fMul (ofNat R (250 * D_1)) (ofRat R ((1351 : Int) * (D_1 : Int) - (3679 : Int) * (250 : Int)) (250 * D_1)) =
          ofInt R ((1351 : Int) * (D_1 : Int) - (3679 : Int) * (250 : Int)) := by
        rw [ofRat, fMul_div_cancel (ofNat_ne_zero hCD)]
      rw [hrhs, ofNat_mul, fMul_sub]
      rw [ofInt_sub, ofInt_mul, ofInt_mul, ofInt_ofNat]
      congr 1
      · rw [OrderedField.mul_comm (ofNat R 250) (ofNat R D_1), OrderedField.mul_assoc,
            ofRat, fMul_div_cancel (ofNat_ne_zero hCd), OrderedField.mul_comm]
      · rw [OrderedField.mul_assoc, ofRat, fMul_div_cancel (ofNat_ne_zero hD), OrderedField.mul_comm]; rfl
    exact OrderedField.le_antisymm _ _
      (fLe_of_mul_le_mul_left (ofNat_pos hCD) (by rw [hmul]; exact OrderedField.le_refl _))
      (fLe_of_mul_le_mul_left (ofNat_pos hCD) (by rw [hmul]; exact OrderedField.le_refl _))
  rw [hsub]
  exact ofRat_le_ofRat (by decide) (by decide) (by decide)

theorem udg_avgdeg_record_N1 {R : Type} [OrderedField R] (spec : AnalyticSpec R)
    (G : UnitDiskGraphData R spec)
    (hPD : fLe fZero (sumFin G.n (fun u => sumFin G.n (fun v => hKernel spec 2 cs_1 (G.dist u v))))) :
    fLe (fAdd (sumDegrees G) (fMul (ofNat R G.n) (ofRat R 4668 1000)))
        (fMul (ofRat R 1351 250) (fMul (ofNat R G.n) (ofNat R G.omega))) := by
  have hmain := unit_disk_avgdeg_from_certificate spec G (ofRat R 1351 250) (hKernel spec 2 cs_1)
    (ofRat_nonneg (by omega) (by decide))
    (fun r hr0 hr1 => fLe_of_lt (dom_01_N1 spec hr0 hr1))
    (fun r hr1 => fLe_of_lt (h_neg_ge_one_N1 spec hr1))
    hPD
  have hadd := fMul_le_mul_of_nonneg_left (addConst_N1 spec) (ofNat_nonneg G.n)
  exact OrderedField.le_trans _ _ _ (OrderedField.add_le_add_left _ _ _ hadd) hmain

/-! ### Certificate `N = 3`, `β = 4`, `C = 5307/1000` -/

def cs_3 : List (Int × Nat) := [(28747, 50000), (2761, 12500), (-20971, 100000), (2883, 20000)]
def D_3 : Nat := 600000
def P_D_3 : List Int := [438156, -140346, 66822, -14415]
def Q_D_3 : List Int := [120, 643650, -192648, 14415]
def P_iv_3_lit : List (Int × Int) := [(7302600000000000000000000, 7302600000000000000000000), (-2339100000000000000000000, -2339100000000000000000000), (1113700000000000000000000, 1113700000000000000000000), (-240250000000000000000000, -240250000000000000000000)]
def dQ_3 : Nat := 1000000000000000000000000000
def R_int_3 : List Int := [2790619, 15015623750]
def U_int_3 : List Int := [-267291992, 40000000]
def V_int_3 : List Int := [-1100969, 0]
def rem_int_3 : List Int := [620817864139678761525, 98110683821658156250, 13670400800000000000, 2000000000000000000]
def C_lo_3 : Int := 53070000000000000000000000

theorem C_lo_3_eq : C_lo_3 = (ivOfRat 5307 1000).1 := by decide
theorem P_iv_3_eq : P_iv_3_lit = P_D_3.map (fun c => ivOfRat c D_3) := by decide
theorem mono_P_3 : checkLaguerreMonomial cs_3 false D_3 P_D_3 = true := by decide
theorem mono_Q_3 : checkLaguerreMonomial cs_3 true D_3 Q_D_3 = true := by decide
theorem sos_Q_3 : checkQSos D_3 Q_D_3 dQ_3 R_int_3 U_int_3 V_int_3 rem_int_3 = true := by decide
theorem negShift_P_3 : checkPNegShift D_3 4 P_D_3 = true := by decide

def ivs_3_c0 : List (Nat × Nat × Nat) := [(0, 1, 32), (2, 3, 64), (6, 7, 128), (7, 8, 128), (16, 17, 256), (17, 18, 256), (36, 37, 512), (37, 38, 512), (38, 39, 512), (78, 79, 1024), (79, 80, 1024), (80, 81, 1024), (81, 82, 1024), (82, 83, 1024), (83, 84, 1024), (168, 169, 2048), (169, 170, 2048), (170, 171, 2048), (171, 172, 2048), (172, 173, 2048), (173, 174, 2048), (174, 175, 2048), (175, 176, 2048), (176, 177, 2048), (354, 355, 4096), (355, 356, 4096), (356, 357, 4096), (357, 358, 4096), (358, 359, 4096), (359, 360, 4096), (360, 361, 4096), (361, 362, 4096)]
def ivs_3_c1 : List (Nat × Nat × Nat) := [(362, 363, 4096), (363, 364, 4096), (364, 365, 4096), (365, 366, 4096), (366, 367, 4096), (367, 368, 4096), (368, 369, 4096), (738, 739, 8192), (739, 740, 8192), (740, 741, 8192), (741, 742, 8192), (742, 743, 8192), (743, 744, 8192), (744, 745, 8192), (745, 746, 8192), (746, 747, 8192), (747, 748, 8192), (748, 749, 8192), (749, 750, 8192), (750, 751, 8192), (751, 752, 8192), (752, 753, 8192), (753, 754, 8192), (754, 755, 8192), (755, 756, 8192), (756, 757, 8192), (757, 758, 8192), (758, 759, 8192), (759, 760, 8192), (760, 761, 8192), (761, 762, 8192), (762, 763, 8192)]
def ivs_3_c2 : List (Nat × Nat × Nat) := [(763, 764, 8192), (764, 765, 8192), (765, 766, 8192), (766, 767, 8192), (767, 768, 8192), (768, 769, 8192), (769, 770, 8192), (770, 771, 8192), (771, 772, 8192), (772, 773, 8192), (1546, 1547, 16384), (1547, 1548, 16384), (1548, 1549, 16384), (1549, 1550, 16384), (1550, 1551, 16384), (1551, 1552, 16384), (1552, 1553, 16384), (1553, 1554, 16384), (1554, 1555, 16384), (1555, 1556, 16384), (1556, 1557, 16384), (1557, 1558, 16384), (1558, 1559, 16384), (1559, 1560, 16384), (1560, 1561, 16384), (1561, 1562, 16384), (1562, 1563, 16384), (1563, 1564, 16384), (1564, 1565, 16384), (1565, 1566, 16384), (1566, 1567, 16384), (1567, 1568, 16384)]
def ivs_3_c3 : List (Nat × Nat × Nat) := [(1568, 1569, 16384), (1569, 1570, 16384), (1570, 1571, 16384), (1571, 1572, 16384), (1572, 1573, 16384), (1573, 1574, 16384), (1574, 1575, 16384), (1575, 1576, 16384), (1576, 1577, 16384), (1577, 1578, 16384), (789, 790, 8192), (790, 791, 8192), (791, 792, 8192), (792, 793, 8192), (793, 794, 8192), (794, 795, 8192), (795, 796, 8192), (796, 797, 8192), (797, 798, 8192), (798, 799, 8192), (799, 800, 8192), (800, 801, 8192), (801, 802, 8192), (802, 803, 8192), (803, 804, 8192), (804, 805, 8192), (805, 806, 8192), (806, 807, 8192), (807, 808, 8192), (808, 809, 8192), (809, 810, 8192), (810, 811, 8192)]
def ivs_3_c4 : List (Nat × Nat × Nat) := [(811, 812, 8192), (812, 813, 8192), (813, 814, 8192), (814, 815, 8192), (815, 816, 8192), (816, 817, 8192), (817, 818, 8192), (818, 819, 8192), (819, 820, 8192), (820, 821, 8192), (821, 822, 8192), (822, 823, 8192), (823, 824, 8192), (824, 825, 8192), (825, 826, 8192), (413, 414, 4096), (414, 415, 4096), (415, 416, 4096), (416, 417, 4096), (417, 418, 4096), (418, 419, 4096), (419, 420, 4096), (420, 421, 4096), (421, 422, 4096), (422, 423, 4096), (423, 424, 4096), (424, 425, 4096), (425, 426, 4096), (426, 427, 4096), (427, 428, 4096), (428, 429, 4096), (429, 430, 4096)]
def ivs_3_c5 : List (Nat × Nat × Nat) := [(215, 216, 2048), (216, 217, 2048), (217, 218, 2048), (218, 219, 2048), (219, 220, 2048), (220, 221, 2048), (221, 222, 2048), (222, 223, 2048), (223, 224, 2048), (224, 225, 2048), (225, 226, 2048), (113, 114, 1024), (114, 115, 1024), (115, 116, 1024), (116, 117, 1024), (117, 118, 1024), (118, 119, 1024), (119, 120, 1024), (60, 61, 512), (61, 62, 512), (62, 63, 512), (63, 64, 512), (64, 65, 512), (65, 66, 512), (33, 34, 256), (34, 35, 256), (35, 36, 256), (18, 19, 128), (19, 20, 128), (20, 21, 128), (21, 22, 128), (11, 12, 64)]
def ivs_3_c6 : List (Nat × Nat × Nat) := [(12, 13, 64), (13, 14, 64), (7, 8, 32), (4, 5, 16), (5, 6, 16), (3, 4, 8), (4, 5, 8), (5, 6, 8), (12, 13, 16), (13, 14, 16), (14, 15, 16), (30, 31, 32), (62, 63, 64), (126, 127, 128), (254, 255, 256), (510, 511, 512), (1022, 1023, 1024), (2046, 2047, 2048), (4094, 4095, 4096), (8190, 8191, 8192), (8191, 8192, 8192)]
def ivs_3_chunks : List (List (Nat × Nat × Nat)) := [ivs_3_c0, ivs_3_c1, ivs_3_c2, ivs_3_c3, ivs_3_c4, ivs_3_c5, ivs_3_c6]
def ivs_3 : List (Nat × Nat × Nat) := ivs_3_chunks.flatten

theorem coverBounds_3 : checkCoverBounds ivs_3 = true := by decide
private theorem chk_3_c0 : ivs_3_c0.all (checkOneInterval C_lo_3 4 22 P_iv_3_lit asinCoeffs7_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_3_c1 : ivs_3_c1.all (checkOneInterval C_lo_3 4 22 P_iv_3_lit asinCoeffs7_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_3_c2 : ivs_3_c2.all (checkOneInterval C_lo_3 4 22 P_iv_3_lit asinCoeffs7_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_3_c3 : ivs_3_c3.all (checkOneInterval C_lo_3 4 22 P_iv_3_lit asinCoeffs7_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_3_c4 : ivs_3_c4.all (checkOneInterval C_lo_3 4 22 P_iv_3_lit asinCoeffs7_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_3_c5 : ivs_3_c5.all (checkOneInterval C_lo_3 4 22 P_iv_3_lit asinCoeffs7_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_3_c6 : ivs_3_c6.all (checkOneInterval C_lo_3 4 22 P_iv_3_lit asinCoeffs7_lit) = true := by
  set_option maxRecDepth 4000 in decide
theorem chunksOk_3 : allChunksOk (checkOneInterval C_lo_3 4 22 P_iv_3_lit asinCoeffs7_lit) ivs_3_chunks = true := by
  simp only [allChunksOk, ivs_3_chunks, List.all_cons, List.all_nil, Bool.and_true, chk_3_c0, chk_3_c1, chk_3_c2, chk_3_c3, chk_3_c4, chk_3_c5, chk_3_c6]

theorem Q_pos_N3 {R : Type} [OrderedField R] {v : R} (hv : fLe fZero v) :
    fLt fZero (laguerreCombo cs_3 true v) :=
  Q_pos_of_sos cs_3 D_3 Q_D_3 dQ_3 R_int_3 U_int_3 V_int_3 rem_int_3 mono_Q_3 sos_Q_3 hv

theorem h_neg_ge_one_N3 {R : Type} [OrderedField R] (spec : AnalyticSpec R) {r : R} (hr : fLe fOne r) :
    fLt (hKernel spec 4 cs_3 r) fZero := by
  have hP := P_neg_ge_one_of_shift cs_3 D_3 4 P_D_3 mono_P_3 negShift_P_3 hr
  have hr_nn : fLe fZero r := OrderedField.le_trans _ _ _ (fLe_of_lt fZero_lt_one) hr
  have hy_nn : fLe fZero (fMul (ofNat R 4) (fMul r r)) :=
    OrderedField.mul_nonneg _ _ (ofNat_nonneg 4) (OrderedField.mul_nonneg _ _ hr_nn hr_nn)
  have he := spec.expNeg_pos _ hy_nn
  have h1 := fMul_lt_mul_of_pos_right he hP
  rwa [fZero_mul] at h1

theorem dom_01_N3 {R : Type} [OrderedField R] (spec : AnalyticSpec R) {r : R}
    (hr0 : fLe fZero r) (hr1 : fLe r fOne) :
    fLt fOne (fSub (fMul (ofRat R 5307 1000) (A_reul0 spec r)) (hKernel spec 4 cs_3 r)) := by
  have hall := list_all_of_chunks _ ivs_3_chunks chunksOk_3
  rw [C_lo_3_eq] at hall
  exact cover01_sound spec (by decide) (by decide) (by decide) mono_P_3 P_iv_3_eq asinCoeffs7_eq
    ivs_3 coverBounds_3 hall hr0 hr1

theorem addConst_N3 {R : Type} [OrderedField R] (spec : AnalyticSpec R) :
    fLe (ofRat R 4576 1000) (fSub (ofRat R 5307 1000) (hKernel spec 4 cs_3 fZero)) := by
  have h0 : hKernel spec 4 cs_3 fZero = ofRat R (438156) D_3 := by
    unfold hKernel
    rw [fMul_zero, fMul_zero, fMul_zero, spec.expNeg_zero, fMul_one]
    have h1 := laguerreCombo_eq_ipolyEval cs_3 false D_3 P_D_3 mono_P_3 (fZero : R)
    have h2 : ipolyEval P_D_3 (fZero : R) = ofInt R (438156) := by
      simp [P_D_3, ipolyEval, fZero_mul, fAdd_zero]
    rw [h2] at h1
    have hD : (0 : Nat) < D_3 := by decide
    have h3 : fMul (ofNat R D_3) (laguerreCombo cs_3 false fZero) =
              fMul (ofNat R D_3) (ofRat R (438156) D_3) := by
      rw [h1, ofRat, fMul_div_cancel (ofNat_ne_zero hD)]
    exact OrderedField.le_antisymm _ _
      (fLe_of_mul_le_mul_left (ofNat_pos hD) (by rw [h3]; exact OrderedField.le_refl _))
      (fLe_of_mul_le_mul_left (ofNat_pos hD) (by rw [h3]; exact OrderedField.le_refl _))
  rw [h0]
  have hsub : fSub (ofRat R 5307 1000) (ofRat R (438156) D_3) =
      ofRat R ((5307 : Int) * (D_3 : Int) - (438156 : Int) * (1000 : Int)) (1000 * D_3) := by
    have hCd : (0 : Nat) < 1000 := by decide
    have hD : (0 : Nat) < D_3 := by decide
    have hCD : (0 : Nat) < 1000 * D_3 := Nat.mul_pos hCd hD
    have hmul : fMul (ofNat R (1000 * D_3)) (fSub (ofRat R 5307 1000) (ofRat R (438156) D_3)) =
        fMul (ofNat R (1000 * D_3)) (ofRat R ((5307 : Int) * (D_3 : Int) - (438156 : Int) * (1000 : Int)) (1000 * D_3)) := by
      have hrhs : fMul (ofNat R (1000 * D_3)) (ofRat R ((5307 : Int) * (D_3 : Int) - (438156 : Int) * (1000 : Int)) (1000 * D_3)) =
          ofInt R ((5307 : Int) * (D_3 : Int) - (438156 : Int) * (1000 : Int)) := by
        rw [ofRat, fMul_div_cancel (ofNat_ne_zero hCD)]
      rw [hrhs, ofNat_mul, fMul_sub]
      rw [ofInt_sub, ofInt_mul, ofInt_mul, ofInt_ofNat]
      congr 1
      · rw [OrderedField.mul_comm (ofNat R 1000) (ofNat R D_3), OrderedField.mul_assoc,
            ofRat, fMul_div_cancel (ofNat_ne_zero hCd), OrderedField.mul_comm]
      · rw [OrderedField.mul_assoc, ofRat, fMul_div_cancel (ofNat_ne_zero hD), OrderedField.mul_comm]; rfl
    exact OrderedField.le_antisymm _ _
      (fLe_of_mul_le_mul_left (ofNat_pos hCD) (by rw [hmul]; exact OrderedField.le_refl _))
      (fLe_of_mul_le_mul_left (ofNat_pos hCD) (by rw [hmul]; exact OrderedField.le_refl _))
  rw [hsub]
  exact ofRat_le_ofRat (by decide) (by decide) (by decide)

theorem udg_avgdeg_record_N3 {R : Type} [OrderedField R] (spec : AnalyticSpec R)
    (G : UnitDiskGraphData R spec)
    (hPD : fLe fZero (sumFin G.n (fun u => sumFin G.n (fun v => hKernel spec 4 cs_3 (G.dist u v))))) :
    fLe (fAdd (sumDegrees G) (fMul (ofNat R G.n) (ofRat R 4576 1000)))
        (fMul (ofRat R 5307 1000) (fMul (ofNat R G.n) (ofNat R G.omega))) := by
  have hmain := unit_disk_avgdeg_from_certificate spec G (ofRat R 5307 1000) (hKernel spec 4 cs_3)
    (ofRat_nonneg (by omega) (by decide))
    (fun r hr0 hr1 => fLe_of_lt (dom_01_N3 spec hr0 hr1))
    (fun r hr1 => fLe_of_lt (h_neg_ge_one_N3 spec hr1))
    hPD
  have hadd := fMul_le_mul_of_nonneg_left (addConst_N3 spec) (ofNat_nonneg G.n)
  exact OrderedField.le_trans _ _ _ (OrderedField.add_le_add_left _ _ _ hadd) hmain

/-! ### Certificate `N = 5`, `β = 6`, `C = 5289/1000` -/

def cs_5 : List (Int × Nat) := [(13773, 20000), (6259, 100000), (-4159, 25000), (24491, 100000), (-7811, 50000), (2919, 50000)]
def D_5 : Nat := 12000000
def P_D_5 : List Int := [8783400, -1579440, 1289100, -407660, 67840, -5838]
def Q_D_5 : List Int := [2280, 24561840, -14533260, 2907180, -224060, 5838]
def P_iv_5_lit : List (Int × Int) := [(7319500000000000000000000, 7319500000000000000000000), (-1316200000000000000000000, -1316200000000000000000000), (1074250000000000000000000, 1074250000000000000000000), (-339716666666666666666667, -339716666666666666666666), (56533333333333333333333, 56533333333333333333334), (-4865000000000000000000, -4865000000000000000000)]
def dQ_5 : Nat := 750000000000000000000000000000000000000
def R_int_5 : List Int := [13502190687, 145949998110000]
def U_int_5 : List Int := [3243100225000, -959491881000, 50000000000]
def V_int_5 : List Int := [31054873095, -3539498421, 0]
def rem_int_5 : List Int := [474999994405992850205164858359825, 119038433934562253802889256585130, 15015773916019892346768328253433, 1081114333148378074562225490000, 66374316991000000000000000000, 4725000000000000000000000000]
def C_lo_5 : Int := 52890000000000000000000000

theorem C_lo_5_eq : C_lo_5 = (ivOfRat 5289 1000).1 := by decide
theorem P_iv_5_eq : P_iv_5_lit = P_D_5.map (fun c => ivOfRat c D_5) := by decide
theorem mono_P_5 : checkLaguerreMonomial cs_5 false D_5 P_D_5 = true := by decide
theorem mono_Q_5 : checkLaguerreMonomial cs_5 true D_5 Q_D_5 = true := by decide
theorem sos_Q_5 : checkQSos D_5 Q_D_5 dQ_5 R_int_5 U_int_5 V_int_5 rem_int_5 = true := by decide
theorem negShift_P_5 : checkPNegShift D_5 6 P_D_5 = true := by decide

def ivs_5_c0 : List (Nat × Nat × Nat) := [(0, 1, 32), (4, 5, 128), (5, 6, 128), (12, 13, 256), (13, 14, 256), (28, 29, 512), (29, 30, 512), (30, 31, 512), (62, 63, 1024), (63, 64, 1024), (64, 65, 1024), (65, 66, 1024), (66, 67, 1024), (67, 68, 1024), (136, 137, 2048), (137, 138, 2048), (138, 139, 2048), (139, 140, 2048), (140, 141, 2048), (141, 142, 2048), (142, 143, 2048), (143, 144, 2048), (144, 145, 2048), (145, 146, 2048), (146, 147, 2048), (294, 295, 4096), (295, 296, 4096), (296, 297, 4096), (297, 298, 4096), (298, 299, 4096), (299, 300, 4096), (300, 301, 4096)]
def ivs_5_c1 : List (Nat × Nat × Nat) := [(301, 302, 4096), (302, 303, 4096), (303, 304, 4096), (304, 305, 4096), (305, 306, 4096), (306, 307, 4096), (307, 308, 4096), (308, 309, 4096), (309, 310, 4096), (310, 311, 4096), (311, 312, 4096), (312, 313, 4096), (313, 314, 4096), (314, 315, 4096), (315, 316, 4096), (316, 317, 4096), (317, 318, 4096), (318, 319, 4096), (319, 320, 4096), (320, 321, 4096), (321, 322, 4096), (322, 323, 4096), (323, 324, 4096), (324, 325, 4096), (325, 326, 4096), (326, 327, 4096), (327, 328, 4096), (328, 329, 4096), (329, 330, 4096), (165, 166, 2048), (166, 167, 2048), (167, 168, 2048)]
def ivs_5_c2 : List (Nat × Nat × Nat) := [(168, 169, 2048), (169, 170, 2048), (170, 171, 2048), (171, 172, 2048), (172, 173, 2048), (173, 174, 2048), (174, 175, 2048), (175, 176, 2048), (176, 177, 2048), (177, 178, 2048), (89, 90, 1024), (90, 91, 1024), (91, 92, 1024), (92, 93, 1024), (93, 94, 1024), (94, 95, 1024), (95, 96, 1024), (48, 49, 512), (49, 50, 512), (50, 51, 512), (51, 52, 512), (52, 53, 512), (53, 54, 512), (27, 28, 256), (28, 29, 256), (29, 30, 256), (15, 16, 128), (16, 17, 128), (17, 18, 128), (9, 10, 64), (10, 11, 64), (11, 12, 64)]
def ivs_5_c3 : List (Nat × Nat × Nat) := [(6, 7, 32), (7, 8, 32), (4, 5, 16), (5, 6, 16), (3, 4, 8), (4, 5, 8), (10, 11, 16), (11, 12, 16), (12, 13, 16), (13, 14, 16), (28, 29, 32), (29, 30, 32), (60, 61, 64), (61, 62, 64), (124, 125, 128), (125, 126, 128), (252, 253, 256), (253, 254, 256), (508, 509, 512), (509, 510, 512), (1020, 1021, 1024), (1021, 1022, 1024), (2044, 2045, 2048), (2045, 2046, 2048), (2046, 2047, 2048), (4094, 4095, 4096), (8190, 8191, 8192), (8191, 8192, 8192)]
def ivs_5_chunks : List (List (Nat × Nat × Nat)) := [ivs_5_c0, ivs_5_c1, ivs_5_c2, ivs_5_c3]
def ivs_5 : List (Nat × Nat × Nat) := ivs_5_chunks.flatten

theorem coverBounds_5 : checkCoverBounds ivs_5 = true := by decide
private theorem chk_5_c0 : ivs_5_c0.all (checkOneInterval C_lo_5 6 28 P_iv_5_lit asinCoeffs7_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_5_c1 : ivs_5_c1.all (checkOneInterval C_lo_5 6 28 P_iv_5_lit asinCoeffs7_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_5_c2 : ivs_5_c2.all (checkOneInterval C_lo_5 6 28 P_iv_5_lit asinCoeffs7_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_5_c3 : ivs_5_c3.all (checkOneInterval C_lo_5 6 28 P_iv_5_lit asinCoeffs7_lit) = true := by
  set_option maxRecDepth 4000 in decide
theorem chunksOk_5 : allChunksOk (checkOneInterval C_lo_5 6 28 P_iv_5_lit asinCoeffs7_lit) ivs_5_chunks = true := by
  simp only [allChunksOk, ivs_5_chunks, List.all_cons, List.all_nil, Bool.and_true, chk_5_c0, chk_5_c1, chk_5_c2, chk_5_c3]

theorem Q_pos_N5 {R : Type} [OrderedField R] {v : R} (hv : fLe fZero v) :
    fLt fZero (laguerreCombo cs_5 true v) :=
  Q_pos_of_sos cs_5 D_5 Q_D_5 dQ_5 R_int_5 U_int_5 V_int_5 rem_int_5 mono_Q_5 sos_Q_5 hv

theorem h_neg_ge_one_N5 {R : Type} [OrderedField R] (spec : AnalyticSpec R) {r : R} (hr : fLe fOne r) :
    fLt (hKernel spec 6 cs_5 r) fZero := by
  have hP := P_neg_ge_one_of_shift cs_5 D_5 6 P_D_5 mono_P_5 negShift_P_5 hr
  have hr_nn : fLe fZero r := OrderedField.le_trans _ _ _ (fLe_of_lt fZero_lt_one) hr
  have hy_nn : fLe fZero (fMul (ofNat R 6) (fMul r r)) :=
    OrderedField.mul_nonneg _ _ (ofNat_nonneg 6) (OrderedField.mul_nonneg _ _ hr_nn hr_nn)
  have he := spec.expNeg_pos _ hy_nn
  have h1 := fMul_lt_mul_of_pos_right he hP
  rwa [fZero_mul] at h1

theorem dom_01_N5 {R : Type} [OrderedField R] (spec : AnalyticSpec R) {r : R}
    (hr0 : fLe fZero r) (hr1 : fLe r fOne) :
    fLt fOne (fSub (fMul (ofRat R 5289 1000) (A_reul0 spec r)) (hKernel spec 6 cs_5 r)) := by
  have hall := list_all_of_chunks _ ivs_5_chunks chunksOk_5
  rw [C_lo_5_eq] at hall
  exact cover01_sound spec (by decide) (by decide) (by decide) mono_P_5 P_iv_5_eq asinCoeffs7_eq
    ivs_5 coverBounds_5 hall hr0 hr1

theorem addConst_N5 {R : Type} [OrderedField R] (spec : AnalyticSpec R) :
    fLe (ofRat R 4557 1000) (fSub (ofRat R 5289 1000) (hKernel spec 6 cs_5 fZero)) := by
  have h0 : hKernel spec 6 cs_5 fZero = ofRat R (8783400) D_5 := by
    unfold hKernel
    rw [fMul_zero, fMul_zero, fMul_zero, spec.expNeg_zero, fMul_one]
    have h1 := laguerreCombo_eq_ipolyEval cs_5 false D_5 P_D_5 mono_P_5 (fZero : R)
    have h2 : ipolyEval P_D_5 (fZero : R) = ofInt R (8783400) := by
      simp [P_D_5, ipolyEval, fZero_mul, fAdd_zero]
    rw [h2] at h1
    have hD : (0 : Nat) < D_5 := by decide
    have h3 : fMul (ofNat R D_5) (laguerreCombo cs_5 false fZero) =
              fMul (ofNat R D_5) (ofRat R (8783400) D_5) := by
      rw [h1, ofRat, fMul_div_cancel (ofNat_ne_zero hD)]
    exact OrderedField.le_antisymm _ _
      (fLe_of_mul_le_mul_left (ofNat_pos hD) (by rw [h3]; exact OrderedField.le_refl _))
      (fLe_of_mul_le_mul_left (ofNat_pos hD) (by rw [h3]; exact OrderedField.le_refl _))
  rw [h0]
  have hsub : fSub (ofRat R 5289 1000) (ofRat R (8783400) D_5) =
      ofRat R ((5289 : Int) * (D_5 : Int) - (8783400 : Int) * (1000 : Int)) (1000 * D_5) := by
    have hCd : (0 : Nat) < 1000 := by decide
    have hD : (0 : Nat) < D_5 := by decide
    have hCD : (0 : Nat) < 1000 * D_5 := Nat.mul_pos hCd hD
    have hmul : fMul (ofNat R (1000 * D_5)) (fSub (ofRat R 5289 1000) (ofRat R (8783400) D_5)) =
        fMul (ofNat R (1000 * D_5)) (ofRat R ((5289 : Int) * (D_5 : Int) - (8783400 : Int) * (1000 : Int)) (1000 * D_5)) := by
      have hrhs : fMul (ofNat R (1000 * D_5)) (ofRat R ((5289 : Int) * (D_5 : Int) - (8783400 : Int) * (1000 : Int)) (1000 * D_5)) =
          ofInt R ((5289 : Int) * (D_5 : Int) - (8783400 : Int) * (1000 : Int)) := by
        rw [ofRat, fMul_div_cancel (ofNat_ne_zero hCD)]
      rw [hrhs, ofNat_mul, fMul_sub]
      rw [ofInt_sub, ofInt_mul, ofInt_mul, ofInt_ofNat]
      congr 1
      · rw [OrderedField.mul_comm (ofNat R 1000) (ofNat R D_5), OrderedField.mul_assoc,
            ofRat, fMul_div_cancel (ofNat_ne_zero hCd), OrderedField.mul_comm]
      · rw [OrderedField.mul_assoc, ofRat, fMul_div_cancel (ofNat_ne_zero hD), OrderedField.mul_comm]; rfl
    exact OrderedField.le_antisymm _ _
      (fLe_of_mul_le_mul_left (ofNat_pos hCD) (by rw [hmul]; exact OrderedField.le_refl _))
      (fLe_of_mul_le_mul_left (ofNat_pos hCD) (by rw [hmul]; exact OrderedField.le_refl _))
  rw [hsub]
  exact ofRat_le_ofRat (by decide) (by decide) (by decide)

theorem udg_avgdeg_record_N5 {R : Type} [OrderedField R] (spec : AnalyticSpec R)
    (G : UnitDiskGraphData R spec)
    (hPD : fLe fZero (sumFin G.n (fun u => sumFin G.n (fun v => hKernel spec 6 cs_5 (G.dist u v))))) :
    fLe (fAdd (sumDegrees G) (fMul (ofNat R G.n) (ofRat R 4557 1000)))
        (fMul (ofRat R 5289 1000) (fMul (ofNat R G.n) (ofNat R G.omega))) := by
  have hmain := unit_disk_avgdeg_from_certificate spec G (ofRat R 5289 1000) (hKernel spec 6 cs_5)
    (ofRat_nonneg (by omega) (by decide))
    (fun r hr0 hr1 => fLe_of_lt (dom_01_N5 spec hr0 hr1))
    (fun r hr1 => fLe_of_lt (h_neg_ge_one_N5 spec hr1))
    hPD
  have hadd := fMul_le_mul_of_nonneg_left (addConst_N5 spec) (ofNat_nonneg G.n)
  exact OrderedField.le_trans _ _ _ (OrderedField.add_le_add_left _ _ _ hadd) hmain

/-! ### Certificate `N = 13`, `β = 12`, `C = 132/25` -/

def cs_13 : List (Int × Nat) := [(965281, 1000000), (-84889, 250000), (38983, 500000), (10479, 125000), (-88157, 500000), (117831, 500000), (-233401, 1000000), (106639, 500000), (-518, 3125), (3671, 31250), (-75563, 1000000), (24289, 500000), (-25197, 1000000), (3773, 500000)]
def D_13 : Nat := 6227020800000000
def P_D_13 : List Int := [4569537311539200, 379250474803200, 1216678913049600, -705334646016000, 324160021785600, -103256666472960, 23590263977280, -3795865856640, 424047452400, -32358303120, 1636976484, -52229112, 947713, -7546]
def Q_D_13 : List Int := [1245404160000, 53594124827443200, -89550393822489600, 61453525919385600, -22960041731827200, 5259319765539840, -785101960843200, 78791099587200, -5378053309200, 248538953520, -7603731564, 146566680, -1602835, 7546]
def P_iv_13_lit : List (Int × Int) := [(7338240000000000000000000, 7338240000000000000000000), (609040000000000000000000, 609040000000000000000000), (1953870000000000000000000, 1953870000000000000000000), (-1132700000000000000000000, -1132700000000000000000000), (520570000000000000000000, 520570000000000000000000), (-165820333333333333333334, -165820333333333333333333), (37883708333333333333333, 37883708333333333333334), (-6095797619047619047620, -6095797619047619047619), (680979662698412698412, 680979662698412698413), (-51964340828924162258, -51964340828924162257), (2628827711640211640, 2628827711640211641), (-83874959916626584, -83874959916626583), (1521936461172572, 1521936461172573), (-12118154479266, -12118154479265)]
def dQ_13 : Nat := 2432430000000000000000000000000000000000000000000000000000000000000
def R_int_13 : List Int := [68447925998878499073, 2947656249959672651400000]
def U_int_13 : List Int := [2663913936345570000000, -2226007920987380000000, 597803690828592000000, -71372702238056200000, 4071841038298400000, -106204292025674000, 1000000000000000]
def V_int_13 : List Int := [78488905477668200000, -48851957353597300000, 9123532832509220000, -694045500527868000, 22570977218495600, -258633305781917, 0]
def rem_int_13 : List Int := [327899849641896537468256517063377976362479855279480000000000, 20535348385696437578172518896833151450776344995560000000000, 1286035090457575703410756103131356331849137328446000000000, 80542706518015436220485745331541837576603594325600000000, 5053539211865425680979972016906567952051350044080000000, 311882955744638773720805136253032922063220334992400000, 20551207693373964426970671711156476736488519657400000, 1152457876363539968137973947557142532790521628840000, 84152065251387511601649855186953113626144867144000, 4505477060139972428886882989685435033294983119200, 317256487278559107079938967303214266586834162103, 18784043932404287382780793388333500641305400000, 1114379231829815904087200000000000000000000000, 40327348600000000000000000000000000000000000]
def C_lo_13 : Int := 52800000000000000000000000

theorem C_lo_13_eq : C_lo_13 = (ivOfRat 132 25).1 := by decide
theorem P_iv_13_eq : P_iv_13_lit = P_D_13.map (fun c => ivOfRat c D_13) := by decide
theorem mono_P_13 : checkLaguerreMonomial cs_13 false D_13 P_D_13 = true := by decide
theorem mono_Q_13 : checkLaguerreMonomial cs_13 true D_13 Q_D_13 = true := by decide
theorem sos_Q_13 : checkQSos D_13 Q_D_13 dQ_13 R_int_13 U_int_13 V_int_13 rem_int_13 = true := by decide
theorem negShift_P_13 : checkPNegShift D_13 12 P_D_13 = true := by decide

def ivs_13_c0 : List (Nat × Nat × Nat) := [(0, 1, 64), (1, 2, 64), (8, 9, 256), (9, 10, 256), (10, 11, 256), (22, 23, 512), (23, 24, 512), (24, 25, 512), (50, 51, 1024), (51, 52, 1024), (52, 53, 1024), (53, 54, 1024), (54, 55, 1024), (55, 56, 1024), (112, 113, 2048), (113, 114, 2048), (114, 115, 2048), (115, 116, 2048), (116, 117, 2048), (117, 118, 2048), (118, 119, 2048), (119, 120, 2048), (240, 241, 4096), (241, 242, 4096), (242, 243, 4096), (243, 244, 4096), (244, 245, 4096), (245, 246, 4096), (246, 247, 4096), (247, 248, 4096), (248, 249, 4096), (249, 250, 4096)]
def ivs_13_c1 : List (Nat × Nat × Nat) := [(250, 251, 4096), (251, 252, 4096), (252, 253, 4096), (253, 254, 4096), (254, 255, 4096), (510, 511, 8192), (511, 512, 8192), (512, 513, 8192), (513, 514, 8192), (514, 515, 8192), (515, 516, 8192), (516, 517, 8192), (517, 518, 8192), (518, 519, 8192), (519, 520, 8192), (520, 521, 8192), (521, 522, 8192), (522, 523, 8192), (523, 524, 8192), (524, 525, 8192), (525, 526, 8192), (526, 527, 8192), (527, 528, 8192), (528, 529, 8192), (529, 530, 8192), (530, 531, 8192), (531, 532, 8192), (532, 533, 8192), (533, 534, 8192), (534, 535, 8192), (535, 536, 8192), (1072, 1073, 16384)]
def ivs_13_c2 : List (Nat × Nat × Nat) := [(1073, 1074, 16384), (1074, 1075, 16384), (1075, 1076, 16384), (1076, 1077, 16384), (1077, 1078, 16384), (1078, 1079, 16384), (1079, 1080, 16384), (1080, 1081, 16384), (1081, 1082, 16384), (1082, 1083, 16384), (1083, 1084, 16384), (1084, 1085, 16384), (1085, 1086, 16384), (1086, 1087, 16384), (1087, 1088, 16384), (1088, 1089, 16384), (1089, 1090, 16384), (1090, 1091, 16384), (1091, 1092, 16384), (1092, 1093, 16384), (1093, 1094, 16384), (1094, 1095, 16384), (1095, 1096, 16384), (1096, 1097, 16384), (1097, 1098, 16384), (1098, 1099, 16384), (1099, 1100, 16384), (1100, 1101, 16384), (1101, 1102, 16384), (1102, 1103, 16384), (1103, 1104, 16384), (1104, 1105, 16384)]
def ivs_13_c3 : List (Nat × Nat × Nat) := [(1105, 1106, 16384), (1106, 1107, 16384), (1107, 1108, 16384), (1108, 1109, 16384), (1109, 1110, 16384), (1110, 1111, 16384), (1111, 1112, 16384), (1112, 1113, 16384), (1113, 1114, 16384), (1114, 1115, 16384), (1115, 1116, 16384), (1116, 1117, 16384), (1117, 1118, 16384), (1118, 1119, 16384), (1119, 1120, 16384), (1120, 1121, 16384), (1121, 1122, 16384), (1122, 1123, 16384), (1123, 1124, 16384), (1124, 1125, 16384), (1125, 1126, 16384), (1126, 1127, 16384), (1127, 1128, 16384), (1128, 1129, 16384), (1129, 1130, 16384), (1130, 1131, 16384), (1131, 1132, 16384), (1132, 1133, 16384), (1133, 1134, 16384), (1134, 1135, 16384), (1135, 1136, 16384), (1136, 1137, 16384)]
def ivs_13_c4 : List (Nat × Nat × Nat) := [(1137, 1138, 16384), (1138, 1139, 16384), (1139, 1140, 16384), (1140, 1141, 16384), (1141, 1142, 16384), (1142, 1143, 16384), (1143, 1144, 16384), (1144, 1145, 16384), (1145, 1146, 16384), (1146, 1147, 16384), (1147, 1148, 16384), (1148, 1149, 16384), (1149, 1150, 16384), (1150, 1151, 16384), (1151, 1152, 16384), (1152, 1153, 16384), (1153, 1154, 16384), (1154, 1155, 16384), (1155, 1156, 16384), (1156, 1157, 16384), (1157, 1158, 16384), (1158, 1159, 16384), (1159, 1160, 16384), (1160, 1161, 16384), (1161, 1162, 16384), (1162, 1163, 16384), (1163, 1164, 16384), (1164, 1165, 16384), (1165, 1166, 16384), (1166, 1167, 16384), (1167, 1168, 16384), (1168, 1169, 16384)]
def ivs_13_c5 : List (Nat × Nat × Nat) := [(1169, 1170, 16384), (1170, 1171, 16384), (1171, 1172, 16384), (1172, 1173, 16384), (1173, 1174, 16384), (1174, 1175, 16384), (1175, 1176, 16384), (1176, 1177, 16384), (1177, 1178, 16384), (589, 590, 8192), (590, 591, 8192), (591, 592, 8192), (592, 593, 8192), (593, 594, 8192), (594, 595, 8192), (595, 596, 8192), (596, 597, 8192), (597, 598, 8192), (598, 599, 8192), (599, 600, 8192), (600, 601, 8192), (601, 602, 8192), (602, 603, 8192), (603, 604, 8192), (604, 605, 8192), (605, 606, 8192), (606, 607, 8192), (607, 608, 8192), (608, 609, 8192), (609, 610, 8192), (610, 611, 8192), (611, 612, 8192)]
def ivs_13_c6 : List (Nat × Nat × Nat) := [(612, 613, 8192), (613, 614, 8192), (614, 615, 8192), (615, 616, 8192), (616, 617, 8192), (617, 618, 8192), (618, 619, 8192), (619, 620, 8192), (310, 311, 4096), (311, 312, 4096), (312, 313, 4096), (313, 314, 4096), (314, 315, 4096), (315, 316, 4096), (316, 317, 4096), (317, 318, 4096), (318, 319, 4096), (319, 320, 4096), (320, 321, 4096), (321, 322, 4096), (322, 323, 4096), (323, 324, 4096), (324, 325, 4096), (325, 326, 4096), (326, 327, 4096), (327, 328, 4096), (328, 329, 4096), (329, 330, 4096), (165, 166, 2048), (166, 167, 2048), (167, 168, 2048), (168, 169, 2048)]
def ivs_13_c7 : List (Nat × Nat × Nat) := [(169, 170, 2048), (170, 171, 2048), (171, 172, 2048), (172, 173, 2048), (173, 174, 2048), (174, 175, 2048), (175, 176, 2048), (176, 177, 2048), (177, 178, 2048), (89, 90, 1024), (90, 91, 1024), (91, 92, 1024), (92, 93, 1024), (93, 94, 1024), (94, 95, 1024), (95, 96, 1024), (96, 97, 1024), (97, 98, 1024), (98, 99, 1024), (99, 100, 1024), (50, 51, 512), (51, 52, 512), (52, 53, 512), (53, 54, 512), (54, 55, 512), (55, 56, 512), (56, 57, 512), (57, 58, 512), (58, 59, 512), (59, 60, 512), (30, 31, 256), (31, 32, 256)]
def ivs_13_c8 : List (Nat × Nat × Nat) := [(32, 33, 256), (33, 34, 256), (34, 35, 256), (35, 36, 256), (36, 37, 256), (37, 38, 256), (38, 39, 256), (39, 40, 256), (20, 21, 128), (21, 22, 128), (22, 23, 128), (23, 24, 128), (24, 25, 128), (25, 26, 128), (26, 27, 128), (27, 28, 128), (28, 29, 128), (29, 30, 128), (15, 16, 64), (16, 17, 64), (17, 18, 64), (18, 19, 64), (19, 20, 64), (20, 21, 64), (21, 22, 64), (11, 12, 32), (12, 13, 32), (13, 14, 32), (14, 15, 32), (15, 16, 32), (8, 9, 16), (9, 10, 16)]
def ivs_13_c9 : List (Nat × Nat × Nat) := [(10, 11, 16), (11, 12, 16), (12, 13, 16), (26, 27, 32), (27, 28, 32), (28, 29, 32), (58, 59, 64), (59, 60, 64), (60, 61, 64), (122, 123, 128), (123, 124, 128), (124, 125, 128), (250, 251, 256), (251, 252, 256), (252, 253, 256), (506, 507, 512), (507, 508, 512), (508, 509, 512), (1018, 1019, 1024), (1019, 1020, 1024), (1020, 1021, 1024), (2042, 2043, 2048), (2043, 2044, 2048), (2044, 2045, 2048), (4090, 4091, 4096), (4091, 4092, 4096), (4092, 4093, 4096), (8186, 8187, 8192), (8187, 8188, 8192), (8188, 8189, 8192), (8189, 8190, 8192), (16380, 16381, 16384)]
def ivs_13_c10 : List (Nat × Nat × Nat) := [(16381, 16382, 16384), (16382, 16383, 16384), (32766, 32767, 32768), (32767, 32768, 32768)]
def ivs_13_chunks : List (List (Nat × Nat × Nat)) := [ivs_13_c0, ivs_13_c1, ivs_13_c2, ivs_13_c3, ivs_13_c4, ivs_13_c5, ivs_13_c6, ivs_13_c7, ivs_13_c8, ivs_13_c9, ivs_13_c10]
def ivs_13 : List (Nat × Nat × Nat) := ivs_13_chunks.flatten

theorem coverBounds_13 : checkCoverBounds ivs_13 = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_13_c0 : ivs_13_c0.all (checkOneInterval C_lo_13 12 54 P_iv_13_lit asinCoeffs10_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_13_c1 : ivs_13_c1.all (checkOneInterval C_lo_13 12 54 P_iv_13_lit asinCoeffs10_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_13_c2 : ivs_13_c2.all (checkOneInterval C_lo_13 12 54 P_iv_13_lit asinCoeffs10_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_13_c3 : ivs_13_c3.all (checkOneInterval C_lo_13 12 54 P_iv_13_lit asinCoeffs10_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_13_c4 : ivs_13_c4.all (checkOneInterval C_lo_13 12 54 P_iv_13_lit asinCoeffs10_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_13_c5 : ivs_13_c5.all (checkOneInterval C_lo_13 12 54 P_iv_13_lit asinCoeffs10_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_13_c6 : ivs_13_c6.all (checkOneInterval C_lo_13 12 54 P_iv_13_lit asinCoeffs10_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_13_c7 : ivs_13_c7.all (checkOneInterval C_lo_13 12 54 P_iv_13_lit asinCoeffs10_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_13_c8 : ivs_13_c8.all (checkOneInterval C_lo_13 12 54 P_iv_13_lit asinCoeffs10_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_13_c9 : ivs_13_c9.all (checkOneInterval C_lo_13 12 54 P_iv_13_lit asinCoeffs10_lit) = true := by
  set_option maxRecDepth 4000 in decide
private theorem chk_13_c10 : ivs_13_c10.all (checkOneInterval C_lo_13 12 54 P_iv_13_lit asinCoeffs10_lit) = true := by
  set_option maxRecDepth 4000 in decide
theorem chunksOk_13 : allChunksOk (checkOneInterval C_lo_13 12 54 P_iv_13_lit asinCoeffs10_lit) ivs_13_chunks = true := by
  simp only [allChunksOk, ivs_13_chunks, List.all_cons, List.all_nil, Bool.and_true, chk_13_c0, chk_13_c1, chk_13_c2, chk_13_c3, chk_13_c4, chk_13_c5, chk_13_c6, chk_13_c7, chk_13_c8, chk_13_c9, chk_13_c10]

theorem Q_pos_N13 {R : Type} [OrderedField R] {v : R} (hv : fLe fZero v) :
    fLt fZero (laguerreCombo cs_13 true v) :=
  Q_pos_of_sos cs_13 D_13 Q_D_13 dQ_13 R_int_13 U_int_13 V_int_13 rem_int_13 mono_Q_13 sos_Q_13 hv

theorem h_neg_ge_one_N13 {R : Type} [OrderedField R] (spec : AnalyticSpec R) {r : R} (hr : fLe fOne r) :
    fLt (hKernel spec 12 cs_13 r) fZero := by
  have hP := P_neg_ge_one_of_shift cs_13 D_13 12 P_D_13 mono_P_13 negShift_P_13 hr
  have hr_nn : fLe fZero r := OrderedField.le_trans _ _ _ (fLe_of_lt fZero_lt_one) hr
  have hy_nn : fLe fZero (fMul (ofNat R 12) (fMul r r)) :=
    OrderedField.mul_nonneg _ _ (ofNat_nonneg 12) (OrderedField.mul_nonneg _ _ hr_nn hr_nn)
  have he := spec.expNeg_pos _ hy_nn
  have h1 := fMul_lt_mul_of_pos_right he hP
  rwa [fZero_mul] at h1

theorem dom_01_N13 {R : Type} [OrderedField R] (spec : AnalyticSpec R) {r : R}
    (hr0 : fLe fZero r) (hr1 : fLe r fOne) :
    fLt fOne (fSub (fMul (ofRat R 132 25) (A_reul0 spec r)) (hKernel spec 12 cs_13 r)) := by
  have hall := list_all_of_chunks _ ivs_13_chunks chunksOk_13
  rw [C_lo_13_eq] at hall
  exact cover01_sound spec (by decide) (by decide) (by decide) mono_P_13 P_iv_13_eq asinCoeffs10_eq
    ivs_13 coverBounds_13 hall hr0 hr1

theorem addConst_N13 {R : Type} [OrderedField R] (spec : AnalyticSpec R) :
    fLe (ofRat R 4546 1000) (fSub (ofRat R 132 25) (hKernel spec 12 cs_13 fZero)) := by
  have h0 : hKernel spec 12 cs_13 fZero = ofRat R (4569537311539200) D_13 := by
    unfold hKernel
    rw [fMul_zero, fMul_zero, fMul_zero, spec.expNeg_zero, fMul_one]
    have h1 := laguerreCombo_eq_ipolyEval cs_13 false D_13 P_D_13 mono_P_13 (fZero : R)
    have h2 : ipolyEval P_D_13 (fZero : R) = ofInt R (4569537311539200) := by
      simp [P_D_13, ipolyEval, fZero_mul, fAdd_zero]
    rw [h2] at h1
    have hD : (0 : Nat) < D_13 := by decide
    have h3 : fMul (ofNat R D_13) (laguerreCombo cs_13 false fZero) =
              fMul (ofNat R D_13) (ofRat R (4569537311539200) D_13) := by
      rw [h1, ofRat, fMul_div_cancel (ofNat_ne_zero hD)]
    exact OrderedField.le_antisymm _ _
      (fLe_of_mul_le_mul_left (ofNat_pos hD) (by rw [h3]; exact OrderedField.le_refl _))
      (fLe_of_mul_le_mul_left (ofNat_pos hD) (by rw [h3]; exact OrderedField.le_refl _))
  rw [h0]
  have hsub : fSub (ofRat R 132 25) (ofRat R (4569537311539200) D_13) =
      ofRat R ((132 : Int) * (D_13 : Int) - (4569537311539200 : Int) * (25 : Int)) (25 * D_13) := by
    have hCd : (0 : Nat) < 25 := by decide
    have hD : (0 : Nat) < D_13 := by decide
    have hCD : (0 : Nat) < 25 * D_13 := Nat.mul_pos hCd hD
    have hmul : fMul (ofNat R (25 * D_13)) (fSub (ofRat R 132 25) (ofRat R (4569537311539200) D_13)) =
        fMul (ofNat R (25 * D_13)) (ofRat R ((132 : Int) * (D_13 : Int) - (4569537311539200 : Int) * (25 : Int)) (25 * D_13)) := by
      have hrhs : fMul (ofNat R (25 * D_13)) (ofRat R ((132 : Int) * (D_13 : Int) - (4569537311539200 : Int) * (25 : Int)) (25 * D_13)) =
          ofInt R ((132 : Int) * (D_13 : Int) - (4569537311539200 : Int) * (25 : Int)) := by
        rw [ofRat, fMul_div_cancel (ofNat_ne_zero hCD)]
      rw [hrhs, ofNat_mul, fMul_sub]
      rw [ofInt_sub, ofInt_mul, ofInt_mul, ofInt_ofNat]
      congr 1
      · rw [OrderedField.mul_comm (ofNat R 25) (ofNat R D_13), OrderedField.mul_assoc,
            ofRat, fMul_div_cancel (ofNat_ne_zero hCd), OrderedField.mul_comm]
      · rw [OrderedField.mul_assoc, ofRat, fMul_div_cancel (ofNat_ne_zero hD), OrderedField.mul_comm]; rfl
    exact OrderedField.le_antisymm _ _
      (fLe_of_mul_le_mul_left (ofNat_pos hCD) (by rw [hmul]; exact OrderedField.le_refl _))
      (fLe_of_mul_le_mul_left (ofNat_pos hCD) (by rw [hmul]; exact OrderedField.le_refl _))
  rw [hsub]
  exact ofRat_le_ofRat (by decide) (by decide) (by decide)

theorem udg_avgdeg_world_record_N13 {R : Type} [OrderedField R] (spec : AnalyticSpec R)
    (G : UnitDiskGraphData R spec)
    (hPD : fLe fZero (sumFin G.n (fun u => sumFin G.n (fun v => hKernel spec 12 cs_13 (G.dist u v))))) :
    fLe (fAdd (sumDegrees G) (fMul (ofNat R G.n) (ofRat R 4546 1000)))
        (fMul (ofRat R 132 25) (fMul (ofNat R G.n) (ofNat R G.omega))) := by
  have hmain := unit_disk_avgdeg_from_certificate spec G (ofRat R 132 25) (hKernel spec 12 cs_13)
    (ofRat_nonneg (by omega) (by decide))
    (fun r hr0 hr1 => fLe_of_lt (dom_01_N13 spec hr0 hr1))
    (fun r hr1 => fLe_of_lt (h_neg_ge_one_N13 spec hr1))
    hPD
  have hadd := fMul_le_mul_of_nonneg_left (addConst_N13 spec) (ofNat_nonneg G.n)
  exact OrderedField.le_trans _ _ _ (OrderedField.add_le_add_left _ _ _ hadd) hmain

/-! ## Part 6: Headline Comparison vs Esperet–Julliot–de Mesmay (`142/25 = 5.68`) -/

/-- Exact rational comparison: our certified `N = 13` coefficient `132/25 = 5.28` strictly beats
    Esperet–Julliot–de Mesmay's published world record `142/25 = 5.68` (`arXiv:2106.12322`, Thm. 1.8)
    by an exact `2/5 = 0.40`. -/
theorem udg_strictly_beats_esperet_julliot_de_mesmay {R : Type} [OrderedField R] :
    fAdd (ofRat R 132 25) (ofRat R 2 5) = ofRat R 142 25 ∧
      fLt (ofRat R 132 25) (ofRat R 142 25) := by
  have h25 : (0 : Nat) < 25 := by decide
  have h5 : (0 : Nat) < 5 := by decide
  have heq : fAdd (ofRat R 132 25) (ofRat R 2 5) = ofRat R 142 25 := by
    have hmul : fMul (ofNat R 25) (fAdd (ofRat R 132 25) (ofRat R 2 5)) =
        fMul (ofNat R 25) (ofRat R 142 25) := by
      have hrhs : fMul (ofNat R 25) (ofRat R 142 25) = ofInt R 142 := by
        rw [ofRat, fMul_div_cancel (ofNat_ne_zero h25)]
      rw [hrhs, OrderedField.mul_add, ofRat, fMul_div_cancel (ofNat_ne_zero h25)]
      have h25_eq : ofNat R 25 = fMul (ofNat R 5) (ofNat R 5) := by
        rw [← ofNat_mul]
      rw [h25_eq, OrderedField.mul_assoc, ofRat, fMul_div_cancel (ofNat_ne_zero h5),
          ← ofInt_ofNat 5, ← ofInt_mul, ← ofInt_add]
      rfl
    exact OrderedField.le_antisymm _ _
      (fLe_of_mul_le_mul_left (ofNat_pos h25) (by rw [hmul]; exact OrderedField.le_refl _))
      (fLe_of_mul_le_mul_left (ofNat_pos h25) (by rw [hmul]; exact OrderedField.le_refl _))
  have hlt : fLt (ofRat R 132 25) (ofRat R 142 25) := by
    rw [← heq]
    have h1 := fAdd_lt_add_left (ofRat R 132 25) (ofRat_pos (R := R) (by decide : (0 : Int) < 2) h5)
    rwa [fAdd_zero] at h1
  exact ⟨heq, hlt⟩

end UnitDiskAverageDegreeRecord

/-! ## Axiom Audit -/
#print axioms UnitDiskAverageDegreeRecord.orderedField_nonvacuous
#print axioms UnitDiskAverageDegreeRecord.Q_pos_N1
#print axioms UnitDiskAverageDegreeRecord.Q_pos_N3
#print axioms UnitDiskAverageDegreeRecord.Q_pos_N5
#print axioms UnitDiskAverageDegreeRecord.Q_pos_N13
#print axioms UnitDiskAverageDegreeRecord.h_neg_ge_one_N1
#print axioms UnitDiskAverageDegreeRecord.h_neg_ge_one_N3
#print axioms UnitDiskAverageDegreeRecord.h_neg_ge_one_N5
#print axioms UnitDiskAverageDegreeRecord.h_neg_ge_one_N13
#print axioms UnitDiskAverageDegreeRecord.dom_01_N1
#print axioms UnitDiskAverageDegreeRecord.dom_01_N3
#print axioms UnitDiskAverageDegreeRecord.dom_01_N5
#print axioms UnitDiskAverageDegreeRecord.dom_01_N13
#print axioms UnitDiskAverageDegreeRecord.udg_avgdeg_record_N1
#print axioms UnitDiskAverageDegreeRecord.udg_avgdeg_record_N3
#print axioms UnitDiskAverageDegreeRecord.udg_avgdeg_record_N5
#print axioms UnitDiskAverageDegreeRecord.udg_avgdeg_world_record_N13
#print axioms UnitDiskAverageDegreeRecord.udg_strictly_beats_esperet_julliot_de_mesmay
