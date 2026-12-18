import CourantBoxes.Families
import CourantBoxes.Regions

/-!
# The certificate interface

The analytic and computational parts of the classification enter as named hypotheses. The
predicate `IsCS b c d L` stands for "the Dirichlet eigenvalue `pi^2 L / d` of the box with
`B = b / d`, `C = c / d` is Courant-sharp". Each field is one published result:

* `productSufficient`: a closed product state is Courant-sharp (analytic).
* `needle`: for `B > 37`, a Courant-sharp eigenvalue carries a closed product state.
* `band`: the same for `8 < B <= 37`, all `C` (nodal certificates, C99 certifier).
* `slab`: the same for `C > 66 B` (exact rational cell certificate).
* `box`: the same for `B <= 8`, `C <= 66 B` (nodal certificates, C99 certifier).

Each region field is bound to the SHA-256 digests of the artifacts that certify it, recorded
below as 256-bit natural numbers.
-/

namespace CourantBoxes

/-- SHA-256 digests of the certificate artifacts, as 256-bit numbers. -/
def digests : List (String × Nat) :=
  [ ("code/courant3d_pass6_nodal_fk_cert.c",
      0x29c380e86c3df5cc32a85f077f1125224e567b4d9cb9e528c93f13eb661d959e),
    ("code/courant3d_pass7_nodal_fk_cert.c",
      0xcd21e6f942b7283d3b4918eb29646af2a06b96eb29ea6fedfcf5696903bd28e7),
    ("code/courant3d_pass2_prefilter.c",
      0x108b6a67c47839585233071022ad6d6b597b9caeebb62369459a7ac99a4076d0),
    ("code/courant3d_pass4.py",
      0x9f8733e6ad4ead3aaced6f02eb457c7c812340d67dadedf5374587e16260fe19),
    ("code/courant3d_pass5.py",
      0x539fb5dad15aa64e487542d91769ca4d90fcd9d1ebe9a43d7855c6be310edf8b),
    ("code/courant3d_pass6.py",
      0xded246e5302904defaac4e5ddd24bd6a2cd43a616ac38d1e9c4d59303ecdb8f6),
    ("code/courant3d_pass7.py",
      0x00a19bfe9cbad9cba6fe3fb5d87349091512dc35232b9eb5ddd51bd717b301ef),
    ("results/band/r2d.txt",
      0x4a5f5a81e02cc49b01db25279e03b2e926c68a3212c00f711a8a43f4ddf74469),
    ("results/band/r3e2.txt",
      0x2cf39f9225d8e1fcd0f8d742593340ce393061724495de7e4d6d089ec23a2358),
    ("results/band/r3s6.txt",
      0x932b30cdc8bcf77c78e90dec0f718853871e824d50cb1924b8e330c614fa054d),
    ("results/band/cert3_O2.txt",
      0x4143d00a2149f20bde307bf3cae8df36be5fe60f2f354b900d3753058b2dedd2),
    ("results/band/cert4_O2.txt",
      0x510caf6bffa6ec841157b03c3ae6457c617c8d40b9c87324ea928d44753a303d),
    ("results/band/cert4b_O2.txt",
      0xddefe9c15bb516029b79b0beee4cf6867e8c940dade6cf5fa8308d88f8293a6e),
    ("results/box/r2d7.txt",
      0xd76abcf4df9a597cb497519e9364dab20fbfbe1c484d0ea361affda4c70b62fd),
    ("results/box/r3s7_bands.txt",
      0x7bd653a9a3434606e4ff654c71012b4710c48cfde344c24e1558c15e2d0e6a84),
    ("results/box/jobs.cert",
      0x60084d59293c4e6f509c65e8be99d3bd3d78d3da809734e1d66ad7865c2e403e),
    ("results/box/cert_summary.txt",
      0xa566da72dd12b1cd6fc3c422b7232686494b4402f2ce9fc30fdc7f82971e8c12),
    ("results/box/SHA256SUMS",
      0xd6acc840636530f9b2532beed065cfac6c93b431cd9128ad4a2fe640fe9afb5f) ]

/-- The digest table is well formed: eighteen entries, every digest fits in 256 bits, and the
digests are pairwise distinct. -/
theorem digests_wellFormed :
    digests.length = 18 ∧ (digests.map Prod.snd).all (· < 2 ^ 256) = true ∧
      ((digests.map Prod.snd).eraseDups).length = 18 := by
  decide

/-- The hypotheses of the classification. -/
structure Certificates (IsCS : Nat → Nat → Nat → Nat → Prop) : Prop where
  /-- Analytic sufficiency of the closed product criterion. -/
  productSufficient : ∀ {b c d m n p : Nat}, Ordered b c d → IsState m n p →
    Below b c d m n p → IsCS b c d (Q b c d m n p)
  /-- Needle region `B > 37`; artifacts `code/courant3d_pass4.py`. -/
  needle : ∀ {b c d L : Nat}, Ordered b c d → 37 * d < b → IsCS b c d L →
    ∃ m n p, IsState m n p ∧ Q b c d m n p = L ∧ Below b c d m n p
  /-- Band `8 < B <= 37`, all `C`; artifacts `code/courant3d_pass6_nodal_fk_cert.c`,
  `code/courant3d_pass6.py` and `results/band`. -/
  band : ∀ {b c d L : Nat}, Ordered b c d → 8 * d < b → b ≤ 37 * d → IsCS b c d L →
    ∃ m n p, IsState m n p ∧ Q b c d m n p = L ∧ Below b c d m n p
  /-- Slab `C > 66 B`; artifact `code/courant3d_pass5.py`. -/
  slab : ∀ {b c d L : Nat}, Ordered b c d → 66 * b < c → IsCS b c d L →
    ∃ m n p, IsState m n p ∧ Q b c d m n p = L ∧ Below b c d m n p
  /-- Box `B <= 8`, `C <= 66 B`; artifacts `code/courant3d_pass7_nodal_fk_cert.c`,
  `code/courant3d_pass7.py` and `results/box`. -/
  box : ∀ {b c d L : Nat}, Ordered b c d → b ≤ 8 * d → c ≤ 66 * b → IsCS b c d L →
    ∃ m n p, IsState m n p ∧ Q b c d m n p = L ∧ Below b c d m n p

end CourantBoxes
