# Counting backwards in Collatz trees

[Download PDF · 7 pages](https://github.com/bbobcik/math/releases/download/conjecture-c-v1.1.1/conjecture-c-synopsis-v1.1.1.pdf) · [TeX source](synopsis.tex) · [Paper and companions](../)

A seven-page illustrated guide to the [proof of Conjecture C](../paper/).
It assumes familiarity with simple algorithms, powers and probability.
The entropy argument and the passage to long random sequences are sketched.

Run the following commands in this directory with Python 3 and Tectonic installed.

~~~sh
python3 ../paper/build.py synopsis
~~~

The output is `build/conjecture-c-synopsis-v1.1.1.pdf`. The build reads the shared
[release version](../paper/version.tex).

The diagrams are drawn directly in the TeX source.
The first build may fetch TeX packages.
