# Five squarings for an extremal odd polynomial

The evaluation starts with the polynomial t and an affine polynomial. Each write retains one buffer. It squares an affine function of the two old values, rescales the square and adds a second affine function. Both functions may have arbitrary real coefficients. The cost counts these writes for the factor h in x h(x²).

* [Paper46CertifiedConclusion.quantitative_gaps](Paper46CertifiedConclusion.lean) proves uniqueness and the strict slope and uniform gaps against the coefficient closure of all four-write outputs.
* [Paper46Octic](Paper46Octic.lean) represents a monic polynomial of degree eight as a quartic square plus a cubic remainder.
* [Paper46Cubic](Paper46Cubic.lean) chooses a center and a multiple of the remainder so the translated quartic is even.
* [Paper46Five.exact_cost](Paper46Five.lean) reaches the same optimizer exactly for every number of writes at least five and excludes every shorter computation. The proof identifies the four-step case of the state recurrence with the model used for the lower bound.

* [Paper46Tower](Paper46Tower.lean) treats the restricted two-buffer rule at all depths. It proves compression and containment of the fixed-degree closure in the four-write closure.

The 30 modules were elaborated with Lean 4.37.0 and replayed against the pinned dependencies. The [source inventory](verified.txt) lists 553 explicit axiom checks. The recorded checks used a shared dependency cache. For a fresh build with Git, Python and Elan installed, run

    lake exe cache get
    python replay.py

The second command checks the source hashes, builds the target and invokes leanchecker. No compiled objects are included. The shorter alternative rational certificate in the paper is outside this formalization. Lean establishes the same quantitative conclusions using its own dyadic certificate.
