# Mathematics

Mathematical preprints and Lean sources.

Boleslav Bobčík · <bolek@bobcik.com> · [Public repository](https://github.com/bbobcik/math)

## Collatz

### Uniform growth of pruned 3x+1 trees

[Download the PDF](https://github.com/bbobcik/math/releases/download/conjecture-c-v1.0.0/conjecture-c.pdf) · [Signed release](https://github.com/bbobcik/math/releases/tag/conjecture-c-v1.0.0) · [TeX sources](collatz/conjecture-c/paper/) · [Lean proof](collatz/formal/)

The preprint proves Applegate–Lagarias Conjecture C. The smallest and largest
pruned inverse trees have the same exponential growth rate, $4/3$, even when
the root varies with depth. The question of whether every positive orbit
reaches 1 remains open.

[Read the statement](collatz/) or [reproduce the proof checks](collatz/conjecture-c/verification/).

### Verify the release

Extract the source archive for the same tag. Put the PDF, its signature,
`SHA256SUMS` and `SHA256SUMS.asc` in the extracted repository root.
Check the [public key](bbobcik.asc) fingerprint against an independently
trusted copy before relying on the signatures.

```sh
gpg --show-keys --fingerprint bbobcik.asc
# D474 A836 70D9 09FD 9221  C014 20FF F260 D3D8 F6EC
gpg --import bbobcik.asc
gpg --verify SHA256SUMS.asc SHA256SUMS
gpg --verify conjecture-c.pdf.asc conjecture-c.pdf
sha256sum -c SHA256SUMS
```
